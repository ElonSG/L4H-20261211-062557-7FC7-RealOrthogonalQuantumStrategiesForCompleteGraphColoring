import Aggregate
import GapRounding

open scoped ComplexOrder
noncomputable section
open Matrix
namespace LW
variable {a b n : ℕ}

/-- Find an empty spectral interval by counting eigenvalues above successive thresholds.
This works in arbitrary dimension, including dimension below 64. -/
theorem split_spectrum (x : Fin a → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i ≤ 1) (ht : ∃ i, 1/36 ≤ x i) :
    ∃ L : Finset (Fin a), 0 < L.card ∧ L.card ≤ 60 ∧
    (∀ i ∈ L, 1/60 ≤ x i) ∧ (∀ i ∈ L, ∀ j ∉ L, 1/6000 ≤ x i - x j) := by
  let t (k : ℕ) : ℝ := 1/60 + (k:ℝ)/6000
  let f (k : ℕ) := Finset.univ.filter fun i => t k ≤ x i
  have mem (i : Fin a) (k : ℕ) : i ∈ f k ↔ t k ≤ x i := by simp [f]
  have pos (i : Fin a) (k : ℕ) (hi : i ∈ f k) : 1/60 ≤ x i :=
    le_trans (le_add_of_nonneg_right (by positivity)) ((mem i k).mp hi)
  have card (k : ℕ) : (f k).card ≤ 60 := by
    have h : ∑ i ∈ f k, (1:ℝ)/60 ≤ 1 :=
      (Finset.sum_le_sum fun i hi => pos i k hi).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)).trans hs)
    rw [Finset.sum_const,nsmul_eq_mul] at h
    exact_mod_cast (show ((f k).card : ℝ) ≤ 60 by linarith)
  have nonempty (k : ℕ) (hk : k ≤ 60) : 0 < (f k).card := by
    obtain ⟨i,hi⟩ := ht
    have u : (k:ℝ) ≤ 60 := by exact_mod_cast hk
    exact Finset.card_pos.mpr ⟨i,(mem i k).mpr (by unfold t; linarith)⟩
  have step (k : ℕ) : t (k+1) = t k + 1/6000 := by unfold t; push_cast; ring
  have sub (k : ℕ) : f (k+1) ⊆ f k := by
    intro i hi
    rw [mem,step] at hi
    rw [mem]; linarith
  have flat : ∃ k < 60, f k = f (k+1) := by
    by_contra! h
    have decreasing (k : ℕ) (hk : k < 60) : (f (k+1)).card < (f k).card := by
      exact Finset.card_lt_card ⟨sub k,fun w => h k hk (Finset.Subset.antisymm w (sub k))⟩
    have c (k : ℕ) (hk : k ≤ 60) : (f k).card + k ≤ 60 := by
      induction k with
      | zero => simpa using card 0
      | succ k ih =>
        have := decreasing k (by omega)
        have := ih (by omega)
        omega
    have := c 60 le_rfl
    have := nonempty 60 le_rfl
    omega
  obtain ⟨k,hk,e⟩ := flat
  refine ⟨f k,nonempty k hk.le,card k,fun i hi => pos i k hi,?_⟩
  intro i hi j hj
  rw [e,mem,step] at hi
  rw [mem] at hj
  linarith

end LW

open Matrix
noncomputable section
namespace LW
variable {a b n : ℕ}

lemma gram_trace (C : Mat a b) : (C*Cᴴ).trace.re = q C := by
  rw [trace_mul_comm]; rfl

lemma weighted (V : Mat 1 a) (C : Mat a b) (U : Mat a a) (x : Fin a → ℝ)
    (hu : Uni U) (he : Uᴴ*(C*Cᴴ)*U = diag x) :
    q (V*C) = ∑ i, Complex.normSq ((V*U) 0 i) * x i := by
  have h : (V*C)*(V*C)ᴴ = (V*U)*(diag x)*(V*U)ᴴ := by
    rw [← he, conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U,hu.2,Matrix.one_mul,← Matrix.mul_assoc U,hu.2,Matrix.one_mul]
  rw [← gram_trace,h]
  simp only [trace,Matrix.diag_apply,Fin.sum_univ_one]
  rw [Matrix.mul_apply]
  simp only [
    LW.diag,mul_diagonal,conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [Complex.normSq_apply]
  ring

theorem density_basis (V : Mat 1 a) (C : Mat a b) (hv : q V = 1)
    (hc : q C ≤ 1) (hbig : 1/36 ≤ q (V*C)) :
    ∃ (U : Mat a a) (x : Fin a → ℝ) (L : Finset (Fin a)), Uni U ∧
      Uᴴ*(C*Cᴴ)*U = diag x ∧ (∀ i, 0 ≤ x i) ∧ 0 < L.card ∧ L.card ≤ 60 ∧
      (∀ i ∈ L, 1/60 ≤ x i) ∧ (∀ i ∈ L, ∀ j ∉ L, 1/6000 ≤ x i - x j) := by
  obtain ⟨U,x,hu,he⟩ := spectral (C*Cᴴ) (by simp)
  have hx (i : Fin a) : 0 ≤ x i := by
    have h := posSemidef_self_mul_conjTranspose (Uᴴ*C)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ C,he] at h
    have e := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).1
    rwa [diagAt,Complex.ofReal_re] at e
  have hs : ∑ i, x i ≤ 1 := by
    have w := congrArg (fun A : Mat a a => A.trace.re) he
    simp only [trace_mul_cycle Uᴴ (C*Cᴴ) U,hu.2,Matrix.one_mul] at w
    rw [gram_trace,LW.diag,trace_diagonal,Complex.re_sum] at w
    simp only [Complex.ofReal_re] at w
    exact w ▸ hc
  have ht : ∃ i, 1/36 ≤ x i := by
    by_contra! h
    rw [weighted V C U x hu he] at hbig
    have hq : q (V*U) = 1 := (preserveR hu V V).trans hv
    rw [formula,Fin.sum_univ_one] at hq
    have p : ∃ i, 0 < Complex.normSq ((V*U) 0 i) := by
      by_contra! hneg
      have d := Finset.sum_nonpos (s:=Finset.univ) fun j _ => hneg j
      linarith
    obtain ⟨i,hi⟩ := p
    have w := Finset.sum_lt_sum
      (s:=Finset.univ) (f:=fun j => Complex.normSq ((V*U) 0 j)*x j)
      (g:=fun j => Complex.normSq ((V*U) 0 j)*(1/36))
      (fun j _ => mul_le_mul_of_nonneg_left (h j).le (Complex.normSq_nonneg _))
      ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (h i) hi⟩
    rw [← Finset.sum_mul,hq] at w
    linarith
  obtain ⟨L,hL⟩ := split_spectrum x hx hs ht
  exact ⟨U,x,L,hu,he,hx,hL⟩

end LW
