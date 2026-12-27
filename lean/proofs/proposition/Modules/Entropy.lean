import Selection
noncomputable section
namespace LW
open Matrix
variable {a b d : ℕ}

def Cols (F : Mat a d) : Prop :=
  ∀ j k, (∑ i, star (F i j)*F i k) = if j=k then 1 else 0

lemma weight (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (he : -(∑ i, w i*Real.log (w i))/Real.log 2 ≤ Real.log 3/Real.log 2) :
    ∃ i, 1/3 ≤ w i := by
  by_contra! h
  have hp : ∃ i, 0 < w i := by
    by_contra! hn
    have := Finset.sum_nonpos (s:=Finset.univ) fun i _ => hn i
    linarith
  obtain ⟨k,hk⟩ := hp
  have low (i : Fin d) (hi : 0 < w i) : Real.log (w i) < -Real.log 3 := by
    rw [← Real.log_inv]
    exact Real.log_lt_log hi (by simpa only [one_div] using h i)
  have t : ∑ i, w i*Real.log (w i) < ∑ i, w i*(-Real.log 3) := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (hw i).eq_or_lt with hz|hz
      · rw [← hz,zero_mul,zero_mul]
      exact (mul_lt_mul_of_pos_left (low i hz) hz).le
    exact ⟨k,Finset.mem_univ k,mul_lt_mul_of_pos_left (low k hk) hk⟩
  rw [← Finset.sum_mul,h1,one_mul] at t
  have := (div_le_div_iff_of_pos_right (Real.log_pos (show (1:ℝ) < 2 by norm_num))).mp he
  linarith

lemma col_norm (L : Mat a d) (hl : Cols L) (k : Fin d) :
    ∑ i, Complex.normSq (L i k) = 1 := by
  have h := congrArg Complex.re (hl k k)
  simp only [ite_true,Complex.re_sum,Complex.one_re] at h
  simpa [Complex.normSq_apply] using h

lemma extract (S : Mat a b) (L : Mat a d) (R : Mat b d) (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hl : Cols L) (hr : Cols R)
    (hs : ∀ i j, S i j = ∑ k, (Real.sqrt (w k):ℂ)*L i k*R j k)
    (he : -(∑ i, w i*Real.log (w i))/Real.log 2 ≤ Real.log 3/Real.log 2) :
    ∃ V : Mat 1 a, q V = 1 ∧ 1/3 ≤ q (V*S) := by
  obtain ⟨k,hk⟩ := weight w hw h1 he
  let V : Mat 1 a := Matrix.of fun _ i => star (L i k)
  have ve (j : Fin b) : (V*S) 0 j = (Real.sqrt (w k):ℂ)*R j k := by
    rw [Matrix.mul_apply]
    simp only [V,of_apply,hs,Finset.mul_sum]
    rw [Finset.sum_comm]
    have e (l : Fin d) : ∑ i, star (L i k)*((Real.sqrt (w l):ℂ)*L i l*R j l) =
        ((Real.sqrt (w l):ℂ)*R j l)*(if k=l then 1 else 0) := by
      rw [← hl k l,Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
    simp only [e,mul_ite,mul_one,mul_zero]
    simp
  refine ⟨V,?_,?_⟩
  · rw [formula,Fin.sum_univ_one]
    simpa [V] using col_norm L hl k
  · rw [formula,Fin.sum_univ_one]
    simp only [ve,Complex.normSq_mul,Complex.normSq_ofReal,← Finset.mul_sum,
      col_norm R hr k,mul_one]
    simpa only [pow_two,Real.mul_self_sqrt (hw k)] using
      (show (1:ℝ)/3 ≤ Real.sqrt (w k)^2 by rwa [Real.sq_sqrt (hw k)])

end LW
