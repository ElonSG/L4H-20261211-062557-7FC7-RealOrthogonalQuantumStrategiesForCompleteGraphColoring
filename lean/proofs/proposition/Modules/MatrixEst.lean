import Basis
open Matrix
noncomputable section
namespace LW
variable {a b c : ℕ}

lemma cs (u v : Fin b → ℂ) : Complex.normSq (∑ j, u j*v j) ≤
    (∑ j, Complex.normSq (u j))*(∑ j, Complex.normSq (v j)) := by
  simp only [Complex.normSq_eq_norm_sq]
  apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => u j*v j)

lemma submult (X : Mat a b) (Y : Mat b c) : q (X*Y) ≤ q X*q Y := by
  rw [formula,formula,formula,Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.sum_comm (f:=fun j k => Complex.normSq (Y j k)),Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  rw [mul_apply]
  exact cs (fun j => X i j) (fun j => Y j k)

lemma comm_bound (P : Mat a a) (R : Mat b b) (C : Mat a b)
    (hR : Rᴴ = R) (hp : Pᴴ = P) (hc : q C ≤ 1) :
    q (P*(C*Cᴴ)-(C*Cᴴ)*P) ≤ 4*q (P*C-C*R) := by
  let E := P*C-C*R
  have h : P*(C*Cᴴ)-(C*Cᴴ)*P = E*Cᴴ-C*Eᴴ := by
    unfold E
    simp only [conjTranspose_sub,conjTranspose_mul,
      hp,hR,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [h]
  have u := submult E Cᴴ
  have v := submult C Eᴴ
  rw [qadj] at u v
  change _ ≤ 4*q E
  nlinarith only [u,v,qsub_le (E*Cᴴ) (C*Eᴴ),mul_le_mul_of_nonneg_left hc (nn E)]

lemma qentry (X : Mat a b) (i : Fin a) (j : Fin b) :
    Complex.normSq (X i j) ≤ q X := by
  rw [formula]
  apply le_trans _ (Finset.single_le_sum (f:=fun k => ∑ l, Complex.normSq (X k l))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

lemma sum_left {n : ℕ} (P : Fin n → Mat a a) (h : ∀ i, Pr (P i)) (S : Mat a b) :
    (∑ i, q (P i*S)) = ip S ((∑ i, P i)*S) := by
  rw [Matrix.sum_mul,ips]
  exact Finset.sum_congr rfl fun i _ => qL (h i) S

lemma sum_right {n : ℕ} (P : Fin n → Mat b b) (h : ∀ i, Pr (P i)) (S : Mat a b) :
    (∑ i, q (S*P i)) = ip S (S*(∑ i, P i)) := by
  rw [Matrix.mul_sum,ips]
  exact Finset.sum_congr rfl fun i _ => qR (h i) S

def total {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b) (S : Mat a b) :=
    ∑ i, ∑ j, q (P i*S*R j)

def same {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b) (S : Mat a b) :=
    ∑ i, q (P i*S*R i)

lemma sum_both {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (h : ∀ i, Pr (P i)) (g : ∀ i, Pr (R i)) (S : Mat a b) :
    total P R S = ip S ((∑ i, P i)*S*(∑ i, R i)) := by
  unfold total
  rw [Matrix.sum_mul, Matrix.sum_mul, ips]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, ips]
  apply Finset.sum_congr rfl
  intro j _
  exact qLR (h i) (g j) S
def overlap (X : Mat a a) (Y : Mat b b) (S : Mat a b) (N : ℝ) :=
    S - (1/N) • (X*S+S*Y)

def limitCost (X : Mat a a) (Y : Mat b b) (S : Mat a b) (r N : ℝ) :=
    r^2*(ip S (overlap X Y S N) + 32/N*q S) + ip S (X*S*Y)

lemma link (S U V C : Mat a b) (hs : U+V=S)
    {n : ℕ} (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) :
    (∑ i, q (P i*U - V*R i)) + same P R S ≤
    2*(ip U ((∑ i, P i)*U) + ip V (V*(∑ i, R i))) ∧
    (∑ i, q (P i*C-C*R i)) ≤
      3*(ip (C-(2:ℝ)•U) ((∑ i, P i)*(C-(2:ℝ)•U)) +
         ip (C-(2:ℝ)•V) ((C-(2:ℝ)•V)*(∑ i,R i)) + 4*(∑ i, q (P i*U-V*R i))) := by
  constructor
  · rw [← sum_left P hp,← sum_right R hr,← hs]
    unfold same
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => split_gap (hp i) (hr i) U V
  rw [← sum_left P hp,← sum_right R hr,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  let A := P i*(C-(2:ℝ)•U)
  let B := (C-(2:ℝ)•V)*R i
  let E := P i*U-V*R i
  have e : P i*C-C*R i=A+(-B)+(2:ℝ)•E := by
    unfold A B E
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]; abel
  have v : q (-B) = q B := by simp [q,ip]
  rw [e]
  have z := qtriple A (-B) ((2:ℝ)•E)
  rw [v,qscale,show (2:ℝ)^2=4 by norm_num] at z
  exact z
end LW
