import Transport

open Matrix
noncomputable section
namespace LW
variable {a b n : ℕ}

abbrev Fam (n a : ℕ) := Fin 3 → Fin n → Mat a a
def Complete (P : Fam n a) := (∀ k i, Pr (P k i)) ∧ (∀ i, ∑ k, P k i = 1)

def score (P : Fam n a) (R : Fam n b) (S : Mat a b) (r : ℝ) :=
  ∑ k, (2*r*same (P k) (R k) S - total (P k) (R k) S)

def err (P : Fin n → Mat a a) (R : Fin n → Mat b b) (S : Mat a b) (r : ℝ) :=
  limitCost (∑ i, P i) (∑ i, R i) S r n - 2*r*same P R S

lemma aggregate (P : Fam n a) (R : Fam n b) (S : Mat a b)
    (hp : Complete P) (hr : Complete R) (hn : (0:ℝ)<n) :
    (∑ k, overlap (∑ i, P k i) (∑ i,R k i) S n) = S := by
  have p : (∑ k, (∑ i, P k i)*S) = (n:ℝ) • S := by
    rw [← Matrix.sum_mul,Finset.sum_comm]
    simp only [hp.2, Matrix.smul_mul, Matrix.one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have v : (∑ k, S*(∑ i, R k i)) = (n:ℝ) • S := by
    rw [← Matrix.mul_sum,Finset.sum_comm]
    simp only [hr.2, Matrix.mul_smul, Matrix.mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  simp only [overlap,Finset.sum_sub_distrib, ← Finset.smul_sum,Finset.sum_add_distrib,p,v,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ hn.ne',one_smul]
  abel

lemma error_total (P : Fam n a) (R : Fam n b) (S : Mat a b) (r : ℝ)
    (hp : Complete P) (hr : Complete R) (hn : (0:ℝ)<n)
    (hs : q S=1) (hscr : r^2 ≤ score P R S r) (ru : r≤2) (rl : 1≤r) :
    ∑ k, err (P k) (R k) S r ≤ 384/(n:ℝ) := by
  have e (k : Fin 3) : err (P k) (R k) S r =
      r^2*(ip S (overlap (∑ i,P k i) (∑ i,R k i) S n) + 32/(n:ℝ)) -
      (2*r*same (P k) (R k) S - total (P k) (R k) S) := by
    rw [err,limitCost,sum_both _ _ (hp.1 k) (hr.1 k),hs]
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← ips,
    aggregate P R S hp hr hn,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold score at hscr
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hscr
  change r^2*(q S+_)-_ ≤ _
  rw [hs]
  push_cast
  have h0 : r^2 ≤ 4 := by nlinarith
  have hn0 : 0 < (n:ℝ) := hn
  have hv : 0 ≤ (96:ℝ)/n := by positivity
  have d := mul_le_mul_of_nonneg_right h0 hv
  simp only [div_eq_mul_inv] at d ⊢
  linarith only [hscr,d]

structure Approx (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (S C : Mat a b) (r : ℝ) : Prop where
  contract : q C ≤ q S
  close : q (C - overlap (∑ i,P i) (∑ i,R i) S n) ≤ err P R S r
  eigen : q ((∑ i,P i)*C-r•C) ≤ 4096*err P R S r
  intertwine : (∑ i, q (P i*C-C*R i)) ≤ 12288*err P R S r

lemma approximate (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hr : ∀ i, Pr (R i)) (S : Mat a b) (r : ℝ)
    (rl : 1≤r) (ru : r≤2) (hn : 32 ≤ (n:ℝ)) :
    ∃ C, Approx P R S C r := by
  obtain ⟨U,V,C,e⟩ := estimates P R hp hr S r rl ru hn
  obtain ⟨f,g⟩ := link S U V C e.split P R hp hr
  let w := ∑ i, q (P i*U-V*R i)
  have w0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => nn _
  have t : w+same P R S ≤ mass (∑ i,P i) (∑ i,R i) U V := f
  have d := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*r by linarith)
  have j := mul_nonneg (show 0 ≤ 2*r-2 by linarith) w0
  have s := e.cost
  have Q := nn ((∑ i,P i)*C-r•C)
  have u : 0 ≤ ip (C-(2:ℝ)•U) ((∑ i,P i)*(C-(2:ℝ)•U)) := by
    rw [← sum_left P hp]; exact Finset.sum_nonneg fun _ _ => nn _
  have v : 0 ≤ ip (C-(2:ℝ)•V) ((C-(2:ℝ)•V)*(∑ i,R i)) := by
    rw [← sum_right R hr]; exact Finset.sum_nonneg fun _ _ => nn _
  refine ⟨C,e.contract,?_,?_,?_⟩
  · unfold err; linarith only [e.close,d,j,w0]
  · unfold err; linarith only [s,d,j,w0,u,v]
  · unfold err; unfold w at d j w0
    linarith only [s,d,j,w0,g,Q]

end LW
