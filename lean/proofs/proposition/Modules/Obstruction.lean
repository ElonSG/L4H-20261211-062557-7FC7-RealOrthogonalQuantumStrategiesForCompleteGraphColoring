import Rotate

noncomputable section
open Matrix DisproofGap
namespace LW
variable {a b n : ℕ}

def ratio : ℝ := 65/64

theorem obstruct (P : Fin n → Mat a a) (hp : ∀ i, Pr (P i))
    (V : Mat 1 a) (C : Mat a b) (hv : q V = 1)
    (hc : q C ≤ 1) (hbig : 1/36 ≤ q (V*C))
    (htrace : q ((∑ i, P i)*C-ratio•C) ≤ 1600000/10^18)
    (hcomm : (∑ i, q (P i*(C*Cᴴ)-(C*Cᴴ)*P i)) ≤ 19000000/10^18) : False := by
  obtain ⟨U,x,L,hu,he,hx,hpos,hcard,hmin,hsep⟩ := density_basis V C hv hc hbig
  let e := Equiv.sumCompl (fun i : Fin a => i ∈ L)
  let A (i : Fin n) := Uᴴ*P i*U
  let B (i : Fin n) := (A i).submatrix e e
  have hB (i : Fin n) : (B i).IsHermitian ∧ B i*B i=B i := by
    have p : Pr (A i) := conj_pr hu (hp i)
    refine ⟨?_,?_⟩
    · change (A i)ᴴ.submatrix e e = _
      rw [p.1]
    · unfold B
      rw [submatrix_mul_equiv,p.2]
  apply contradiction_from_diagonal_state B (x ∘ e) hB (fun i => hx (e i))
  · exact fun i j => hsep i.1 i.2 j.1 j.2
  · intro j
    change 1/6000 ≤ x j.1
    linarith [hmin j.1 j.2]
  · simpa only [Fintype.card_coe] using hpos
  · have h : L.card < 64 := by omega
    simpa only [Fintype.card_coe] using h
  · have tr : ((∑ i, B i)-((65/64:ℝ):ℂ) • 1) =
        (Uᴴ*(∑ i, P i)*U-(ratio:ℂ) • (1:Mat a a)).submatrix e e := by
      ext i j
      simp only [B,A,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,submatrix_apply,
        Matrix.mul_sum,Matrix.sum_mul,Matrix.one_apply,e.injective.eq_iff,ratio]
    rw [tr,reweighted,transfer_sq C U _ _ _ hu he]; exact htrace
  · refine le_trans (le_of_eq ?_) hcomm
    apply Finset.sum_congr rfl; intro i _
    have d : diagonal (Complex.ofReal ∘ (x ∘ e)) = (diag x).submatrix e e := by
      rw [LW.diag,submatrix_diagonal_equiv]; rfl
    rw [d]
    unfold B
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    change frobSq ((A i*diag x-diag x*A i).submatrix e e) = _
    rw [refrob]
    exact transfer_comm C U (P i) x hu he

end LW
