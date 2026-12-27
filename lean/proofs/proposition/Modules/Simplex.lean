import Obstruction
noncomputable section
namespace LW.Simplex
open Matrix
variable {n : ℕ}

abbrev M := Mat 65 65
def J : M := Matrix.of fun _ _ => 1
def H : M := 1-(1/65:ℂ)•J
def S : M := (1/8:ℝ)•H
def E (i : Fin n) : M := diagonal fun j : Fin 65 => if j.val=i.val then 1 else 0
def P (i : Fin n) : M := ratio • (H*E i*H)

lemma JJ : J*J = (65:ℂ)•J := by
  ext i j; simp [Matrix.mul_apply,J]

lemma prH : Pr H := by
  have hj : Jᴴ=J := by ext; simp [J]
  constructor
  · simp [H,hj]
  unfold H
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,JJ,smul_smul,smul_smul]
  norm_num

lemma normal : q S = 1 := by
  have ht : H.trace = 64 := by
    rw [H,trace_sub,trace_one,trace_smul]
    have tj : J.trace = 65 := by simp [J,trace]
    rw [tj]; norm_num
  rw [S,qscale,q,ip,prH.1,prH.2,ht]
  norm_num

lemma elem (i : Fin n) : E i*H*E i = (64/65:ℝ)•E i := by
  ext j k
  simp only [E,mul_diagonal,diagonal_mul,Matrix.smul_apply,diagonal_apply,
    H,Matrix.sub_apply,Matrix.one_apply,J,Matrix.of_apply,Complex.real_smul,smul_eq_mul]
  by_cases h : j = k
  · subst k
    by_cases t : j.val = i.val <;> norm_num [t]
  by_cases t : j.val = i.val
  · have tk : k.val ≠ i.val := fun h' => h (Fin.ext (t.trans h'.symm))
    simp [h,tk]
  simp [h,t]

lemma prP (i : Fin n) : Pr (P i) := by
  have he : (E i)ᴴ = E i := by
    ext j k
    by_cases h : j=k
    · subst k; simp [E]
    simp [E,h,Ne.symm h]
  constructor
  · simp only [P,conjTranspose_smul,conjTranspose_mul,he,prH.1,star_trivial,Matrix.mul_assoc]
  unfold P
  rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (H*E i) H H,prH.2]
  rw [Matrix.mul_assoc H (E i),Matrix.mul_assoc H,elem,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,smul_smul,mul_assoc,show ratio*(64/65:ℝ)=1 by norm_num [ratio],mul_one,Matrix.mul_assoc H (E i)]
lemma sumE (hn : 65 ≤ n) : ∑ i : Fin n, E i = 1 := by
  ext j k
  simp only [E,Matrix.sum_apply,diagonal_apply,Matrix.one_apply]
  by_cases h : j=k
  · subst k
    let i : Fin n := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
    have e (x : Fin n) : j.val=x.val ↔ i=x := by change i.val=x.val ↔ i=x; exact Fin.ext_iff.symm
    simp [e]
  simp [h]

lemma sumP (hn : 65 ≤ n) : ∑ i : Fin n, P i = ratio • H := by
  simp only [P,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,sumE hn,prH.2,mul_one]

lemma support (i : Fin n) : P i*H = P i ∧ H*P i = P i := by
  unfold P
  constructor
  · rw [Matrix.smul_mul,Matrix.mul_assoc,prH.2]
  · rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,prH.2]

lemma diagS (i : Fin n) : P i*S*P i = P i*S := by
  rw [S,Matrix.mul_smul,(support i).1,Matrix.smul_mul,(prP i).2]

lemma scS (hn : 65 ≤ n) :
    (∑ i : Fin n, P i)*S = ratio • S ∧ S*(∑ i : Fin n, P i) = ratio • S := by
  rw [sumP hn,S]
  constructor
  · rw [Matrix.smul_mul,Matrix.mul_smul,prH.2]
  · rw [Matrix.mul_smul,Matrix.smul_mul,prH.2]

lemma diagonal (hn : 65 ≤ n) : same (P (n:=n)) P S = ratio := by
  unfold same
  simp only [diagS]
  rw [sum_left P prP,(scS hn).1,sc]
  change ratio*q S = ratio
  rw [normal,mul_one]

lemma all_pairs (hn : 65 ≤ n) : total (P (n:=n)) P S = ratio^2 := by
  rw [sum_both P P prP prP,(scS hn).1,Matrix.smul_mul,(scS hn).2,sc,sc]
  change ratio*(ratio*q S) = ratio^2
  rw [normal]; ring

end LW.Simplex
