import MatrixEst
import LowScalar
open Matrix LowWeight
noncomputable section
namespace LW
variable {a b : ℕ}

abbrev Mask (a b : ℕ) := Fin a → Fin b → ℝ
def mask (S : Mat a b) (f : Mask a b) : Mat a b := fun i j => (f i j:ℂ)*S i j
def avg (S : Mat a b) (f : Mask a b) := ∑ i, ∑ j, f i j * Complex.normSq (S i j)

lemma avg_le (S : Mat a b) (f g : Mask a b) (h : ∀ i j, f i j ≤ g i j) :
    avg S f ≤ avg S g := by
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (Complex.normSq_nonneg _)

lemma mask_q (S : Mat a b) (f : Mask a b) :
    q (mask S f) = avg S (fun i j => (f i j)^2) := by
  simp only [formula,avg,mask,Complex.normSq_mul,Complex.normSq_ofReal,sq]

lemma mask_ip (S : Mat a b) (f g : Mask a b) :
    ip (mask S f) (mask S g) = avg S (fun i j => f i j*g i j) := by
  rw [ip_formula,avg]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp [mask,Complex.normSq_apply]
  ring

lemma mask_ip_one (S : Mat a b) (f : Mask a b) :
    ip S (mask S f) = avg S f := by
  have e := mask_ip S (fun _ _ => 1) f
  rw [show mask S (fun _ _ => 1) = S by ext; simp [mask]] at e
  simpa only [one_mul] using e

lemma mask_left (x : Fin a → ℝ) (S : Mat a b) (f : Mask a b) :
    diag x * mask S f = mask S (fun i j => x i * f i j) := by
  ext i j; simp [diag,diagonal_mul,mask,mul_assoc]
lemma mask_right (y : Fin b → ℝ) (S : Mat a b) (f : Mask a b) :
    mask S f * diag y = mask S (fun i j => y j * f i j) := by
  ext i j; simp [diag,mul_diagonal,mask]; ring
lemma mask_diff (S : Mat a b) (f g : Mask a b) (t : ℝ) :
    mask S f - t • mask S g = mask S (fun i j => f i j-t*g i j) := by
  ext i j; simp [mask,Complex.real_smul]; ring

lemma overlap_d (S : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) (N : ℝ) :
    overlap (diag x) (diag y) S N = mask S (fun i j => 1-(x i+y j)/N) := by
  ext i j
  simp [overlap,diag,mask,diagonal_mul,mul_diagonal,Complex.real_smul]
  ring

def mass (X : Mat a a) (Y : Mat b b) (U V : Mat a b) :=
  2*(ip U (X*U)+ip V (V*Y))

lemma budget_d (S : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) (r N : ℝ) (u v : Mask a b)
    (e : ∀ i j, 2*(x i*(u i j)^2+y j*(v i j)^2) = harm (x i) (y j)) :
    limitCost (diag x) (diag y) S r N -
      2*r*mass (diag x) (diag y) (mask S u) (mask S v) =
      avg S (fun i j => budget r N (x i) (y j)) := by
  have e0 : diag x * S * diag y = mask S (fun i j => x i*y j) := by
    ext i j; simp [diag,mul_diagonal,diagonal_mul,mask]; ring
  rw [limitCost,mass,overlap_d,e0,mask_ip_one,mask_ip_one,formula,mask_left,mask_right,
    mask_ip,mask_ip]
  simp only [avg,Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [budget,gain,← e]
  ring

lemma mask_estimate (S : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) (r N : ℝ)
    (c u v : Mask a b) (hc : ∀ i j, c i j = cut (x i) (y j))
    (he : ∀ i j, x i*(c i j-2*u i j)^2 + y j*(c i j-2*v i j)^2 =
      (x i+y j)*(c i j)^2-4*c i j*harm (x i) (y j)+2*harm (x i) (y j))
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 32 ≤ N)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) N) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) N) :
    let C := mask S c
    let U := mask S u
    let V := mask S v
    q (diag x * C - r • C) +
      (ip (C-(2:ℝ)•U) (diag x * (C-(2:ℝ)•U)) +
       ip (C-(2:ℝ)•V) ((C-(2:ℝ)•V)*diag y)) ≤
       4096*avg S (fun i j => budget r N (x i) (y j)) := by
  intro C U V
  unfold C U V
  simp only [mask_left,mask_diff,mask_right,mask_ip,mask_q]
  simp only [avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  have h := (balance r N (x i) (y j) hr hr' hn (hx i).1 (hy j).1 (hx i).2 (hy j).2).2.2
  rw [← hc i j,← he i j] at h
  have h1 := mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg (S i j))
  have h2 := mul_nonneg (sq_nonneg ((y j-r)*c i j)) (Complex.normSq_nonneg (S i j))
  linarith only [h1,h2]

end LW
