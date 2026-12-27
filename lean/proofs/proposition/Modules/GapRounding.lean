import Mathlib

namespace DisproofGap

noncomputable def nearestBit (x : ℝ) : ℤ := if x ≤ 1/2 then 0 else 1

lemma rounding_error (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    |x-(nearestBit x:ℝ)| ≤ 2*x*(1-x) := by
  by_cases h : x ≤ 1/2
  · unfold nearestBit
    rw [ite_eq_left h,Int.cast_zero,sub_zero,abs_of_nonneg h₀]
    nlinarith only [mul_nonneg h₀ (show 0 ≤ 1-2*x by linarith)]
  · have hx : 0 ≤ 2*x-1 := by linarith
    have hn : x-1 ≤ 0 := by linarith
    unfold nearestBit
    rw [ite_eq_right h,Int.cast_one,abs_of_nonpos hn]
    nlinarith only [mul_nonneg hx (show 0 ≤ 1-x by linarith)]

theorem sum_rounding {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ u i) (h₁ : ∀ i, u i ≤ 1) :
    ∃ z : ℤ, |(∑ i, u i)-(z:ℝ)| ≤ 2*(∑ i, u i*(1-u i)) := by
  refine ⟨∑ i, nearestBit (u i),?_⟩
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ i, |u i-(nearestBit (u i):ℝ)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [mul_assoc] using rounding_error (u i) (h₀ i) (h₁ i)

lemma gap_entry (x y : ℝ) (z : ℂ) (h : 1/6000 ≤ x-y) :
    Complex.normSq z ≤ 6000^2*Complex.normSq (((x-y:ℝ):ℂ)*z) := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  have h' : (1:ℝ) ≤ 6000^2*(x-y)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ x-y-1/6000 by linarith)
      (show 0 ≤ x-y+1/6000 by linarith)]
  have he := mul_le_mul_of_nonneg_right h' (Complex.normSq_nonneg z)
  nlinarith only [he]

theorem final_distance (v w z : ℝ) (h1 : |v-w| ≤ (1000000:ℝ)/10^9)
    (h2 : |w-z| ≤ 1368000000000000/10^18) :
    |v-z| < (1:ℝ)/64 := by
  calc
    _ = |(v-w)+(w-z)| := by ring_nf
    _ ≤ |v-w|+|w-z| := abs_add_le ..
    _ ≤ (1000000:ℝ)/10^9 + 1368000000000000/10^18 := add_le_add h1 h2
    _ < _ := by norm_num


open scoped Matrix ComplexOrder
open Matrix

section Compression
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

theorem compressed_effect (P : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (hp : P.IsHermitian) (hP : P*P=P) :
    P.toBlocks₁₁.PosSemidef ∧ (1-P.toBlocks₁₁).PosSemidef := by
  have hp' : Pᴴ=P := hp
  have h : P.PosSemidef := by simpa only [hp', hP] using posSemidef_conjTranspose_mul_self P
  have hpc : (1-P)ᴴ=1-P := by simp [hp']
  have hpc' : (1-P)*(1-P)=1-P := by noncomm_ring [hP]
  have hc : (1-P).PosSemidef := by
    have hm : (1-P)ᴴ*(1-P)=1-P := by rw [hpc,hpc']
    exact hm ▸ posSemidef_conjTranspose_mul_self (1-P)
  refine ⟨h.submatrix Sum.inl,?_⟩
  have he : (1-P).submatrix Sum.inl Sum.inl = 1-P.toBlocks₁₁ := by
    ext i j
    simp [Matrix.toBlocks₁₁,Matrix.sub_apply,Matrix.one_apply]
  rw [← he]
  exact hc.submatrix Sum.inl

omit [DecidableEq a] [DecidableEq b] in
theorem compressed_defect (P : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (hp : P.IsHermitian) (hP : P*P=P) :
    P.toBlocks₁₁ - P.toBlocks₁₁ * P.toBlocks₁₁ =
      P.toBlocks₂₁ᴴ * P.toBlocks₂₁ := by
  have he : P.toBlocks₁₂ = P.toBlocks₂₁ᴴ := by
    ext i j
    exact (congrArg (fun (A : Matrix (a ⊕ b) (a ⊕ b) ℂ) => A (Sum.inl i) (Sum.inr j))
      (show Pᴴ=P from hp)).symm
  have hblock : (P*P).toBlocks₁₁ =
      P.toBlocks₁₁*P.toBlocks₁₁ + P.toBlocks₁₂*P.toBlocks₂₁ := by
    conv_lhs =>
      congr
      rw [← Matrix.fromBlocks_toBlocks P,Matrix.fromBlocks_multiply]
    rfl
  have hpblock := congrArg Matrix.toBlocks₁₁ hP
  rw [hblock,he] at hpblock
  exact sub_eq_of_eq_add' hpblock.symm

end Compression

section Spectrum
variable {a : Type*} [Fintype a] [DecidableEq a]

theorem trace_square_eigenvalues (A : Matrix a a ℂ) (hA : A.IsHermitian) :
    (A*A).trace.re = ∑ i, (hA.eigenvalues i)^2 := by
  let U := hA.eigenvectorUnitary
  let G : Matrix a a ℂ := diagonal (Complex.ofReal ∘ hA.eigenvalues)
  have h : A = Unitary.conjStarAlgAut ℂ (Matrix a a ℂ) U G := hA.spectral_theorem
  conv_lhs => rw [h,← map_mul]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,diagonal_mul_diagonal,trace_diagonal,
    Complex.re_sum]
  simp only [Function.comp_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pow_two]

theorem eigenvalue_interval (A : Matrix a a ℂ) (hA : A.PosSemidef)
    (hC : (1-A).PosSemidef) (i : a) :
    hA.isHermitian.eigenvalues i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨hA.eigenvalues_nonneg i,?_⟩
  let U := star hA.isHermitian.eigenvectorUnitary
  have hconj : (Unitary.conjStarAlgAut ℂ (Matrix a a ℂ) U (1-A)).PosSemidef := by
    simp only [Unitary.conjStarAlgAut_apply]
    exact ((show IsUnit (U : Matrix a a ℂ) from Unitary.isUnit_coe)).posSemidef_star_right_conjugate_iff.mpr hC
  rw [map_sub,map_one,hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary] at hconj
  have hdiag : (1-diagonal (Complex.ofReal ∘ hA.isHermitian.eigenvalues) : Matrix a a ℂ) =
      diagonal (fun j => 1-(hA.isHermitian.eigenvalues j:ℂ)) := by
    ext j k
    rw [Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    split <;> simp
  change (1-diagonal (Complex.ofReal ∘ hA.isHermitian.eigenvalues) : Matrix a a ℂ).PosSemidef at hconj
  rw [hdiag,Matrix.posSemidef_diagonal_iff] at hconj
  have h := Complex.nonneg_iff.mp (hconj i)
  simp at h
  exact h

theorem round_effect_trace (A : Matrix a a ℂ) (hA : A.PosSemidef)
    (hC : (1-A).PosSemidef) :
    ∃ z : ℤ, |A.trace.re-(z:ℝ)| ≤ 2*((A-A*A).trace.re) := by
  let u := hA.isHermitian.eigenvalues
  have htrace : A.trace.re = ∑ i, u i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    simp [u]
  have he : (A-A*A).trace.re = ∑ i, u i*(1-u i) := by
    rw [trace_sub,Complex.sub_re,htrace,trace_square_eigenvalues A hA.isHermitian,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [u]
    ring
  rw [htrace,he]
  exact sum_rounding u (fun i => (eigenvalue_interval A hA hC i).1)
    (fun i => (eigenvalue_interval A hA hC i).2)

end Spectrum

theorem round_compressed_projection {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (P : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (hp : P.IsHermitian) (hP : P*P=P) :
    ∃ z : ℤ, |P.toBlocks₁₁.trace.re-(z:ℝ)|
      ≤ 2*(P.toBlocks₂₁ᴴ*P.toBlocks₂₁).trace.re := by
  obtain ⟨h₁,h₂⟩ := compressed_effect P hp hP
  rw [← compressed_defect P hp hP]
  exact round_effect_trace P.toBlocks₁₁ h₁ h₂



section GapBlocks
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

noncomputable def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

omit [DecidableEq a] [DecidableEq b] in
theorem trace_gram (C : Matrix b a ℂ) :
    (Cᴴ * C).trace.re = frobSq C := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,frobSq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change (((starRingEnd ℂ) (C i j)) * C i j).re = _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem block_le_commutator (P : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (u : a ⊕ b → ℝ)
    (hsep : ∀ i j, 1/6000 ≤ u (Sum.inl i)-u (Sum.inr j)) :
    frobSq P.toBlocks₂₁ ≤
      6000^2*frobSq (P * diagonal (Complex.ofReal ∘ u) - diagonal (Complex.ofReal ∘ u)*P) := by
  let C := P * diagonal (Complex.ofReal ∘ u) - diagonal (Complex.ofReal ∘ u)*P
  have he (i : b) (j : a) :
      C (Sum.inr i) (Sum.inl j) =
        (((u (Sum.inl j)-u (Sum.inr i):ℝ):ℂ) * P.toBlocks₂₁ i j) := by
    simp only [C,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Function.comp_apply,Complex.ofReal_sub,Matrix.toBlocks₂₁,Matrix.of_apply]
    ring
  change frobSq P.toBlocks₂₁ ≤ 6000^2*frobSq C
  calc
    _ ≤ ∑ i : b, ∑ j : a, 6000^2 * Complex.normSq (C (Sum.inr i) (Sum.inl j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [he]
      exact gap_entry _ _ _ (hsep j i)
    _ = 6000^2*(∑ i : b, ∑ j : a, Complex.normSq (C (Sum.inr i) (Sum.inl j))) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold frobSq
      simp only [Fintype.sum_sum_type]
      have h (i : b) :
          (∑ j : a, Complex.normSq (C (Sum.inr i) (Sum.inl j))) ≤
             (∑ j : a, Complex.normSq (C (Sum.inr i) (Sum.inl j))) +
               (∑ j : b, Complex.normSq (C (Sum.inr i) (Sum.inr j))) := by
        have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => Complex.normSq_nonneg (C (Sum.inr i) (Sum.inr j)))
        linarith
      have h0 :
          0 ≤ ∑ i : a,
            ((∑ j : a, Complex.normSq (C (Sum.inl i) (Sum.inl j))) +
               ∑ j : b, Complex.normSq (C (Sum.inl i) (Sum.inr j))) := by
        apply Finset.sum_nonneg
        intro i hi
        exact add_nonneg (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
          (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
      linarith only [Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i),h0]

theorem round_family_with_gap {ι : Type*} [Fintype ι]
    (P : ι → Matrix (a ⊕ b) (a ⊕ b) ℂ) (u : a ⊕ b → ℝ)
    (hP : ∀ i, (P i).IsHermitian ∧ P i*P i=P i)
    (hsep : ∀ i j, 1/6000 ≤ u (Sum.inl i)-u (Sum.inr j)) :
    ∃ z : ℤ, |(∑ i, (P i).toBlocks₁₁.trace.re) - (z:ℝ)| ≤
      2*6000^2*(∑ i, frobSq (P i*diagonal (Complex.ofReal ∘ u) -
          diagonal (Complex.ofReal ∘ u)*P i)) := by
  choose zi hzi using fun i => round_compressed_projection (P i) (hP i).1 (hP i).2
  refine ⟨∑ i, zi i,?_⟩
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := block_le_commutator (P i) u hsep
  have h' := hzi i
  rw [trace_gram] at h'
  nlinarith only [h,h']

end GapBlocks



section FinalTrace
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

noncomputable def weightedSq (A : Matrix (a ⊕ b) (a ⊕ b) ℂ) (u : a ⊕ b → ℝ) : ℝ :=
  ∑ j, u j * ∑ i, Complex.normSq (A i j)

theorem weighted_trace_le (X : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    (u : a ⊕ b → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hpos : ∀ j : a, 1/6000 ≤ u (Sum.inl j))
    (r : ℝ) (q : ℝ) (hq : weightedSq (X-(r:ℂ) • 1) u ≤ q) :
    (X.toBlocks₁₁.trace.re-(Fintype.card a:ℝ)*r)^2 ≤
      (Fintype.card a:ℝ)*6000*q := by
  let M : Matrix (a ⊕ b) (a ⊕ b) ℂ := X-(r:ℂ) • 1
  let e (j : a) := (X (Sum.inl j) (Sum.inl j)).re-r
  have he (j : a) : e j ^ 2 ≤ Complex.normSq (M (Sum.inl j) (Sum.inl j)) := by
    simp only [e,M,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
      mul_one,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [sq_nonneg (X (Sum.inl j) (Sum.inl j)).im]
  have hcol (j : a) :
      (e j)^2 ≤ 6000*(u (Sum.inl j)*∑ i, Complex.normSq (M i (Sum.inl j))) := by
    have hsum : Complex.normSq (M (Sum.inl j) (Sum.inl j)) ≤
        ∑ i, Complex.normSq (M i (Sum.inl j)) :=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun i : a ⊕ b => Complex.normSq (M i (Sum.inl j)))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ (Sum.inl j))
    have hm := mul_le_mul_of_nonneg_left (he j |>.trans hsum) (hu (Sum.inl j))
    have hm' := mul_le_mul_of_nonneg_right (hpos j) (sq_nonneg (e j))
    nlinarith only [hm,hm']
  have hE : ∑ j, (e j)^2 ≤ 6000*q := by
    calc
      _ ≤ ∑ j : a, 6000*(u (Sum.inl j)*∑ i, Complex.normSq (M i (Sum.inl j))) :=
        Finset.sum_le_sum (fun j _ => hcol j)
      _ = 6000*(∑ j : a, u (Sum.inl j)*∑ i, Complex.normSq (M i (Sum.inl j))) := by rw [Finset.mul_sum]
      _ ≤ 6000*q := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        change weightedSq M u ≤ q at hq
        unfold weightedSq at hq
        rw [Fintype.sum_sum_type] at hq
        have hn : 0 ≤ ∑ j : b, u (Sum.inr j)*∑ i, Complex.normSq (M i (Sum.inr j)) :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (hu _) (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)))
        linarith
  have htr : X.toBlocks₁₁.trace.re-(Fintype.card a:ℝ)*r = ∑ j, e j := by
    simp only [e,Matrix.trace,Matrix.diag,Matrix.toBlocks₁₁,Matrix.of_apply,
      Complex.re_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rw [htr]
  have hcs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=e)
  simp only [Finset.card_univ] at hcs
  have hcard : 0 ≤ (Fintype.card a:ℝ) := by exact_mod_cast Nat.zero_le (Fintype.card a)
  have h := mul_le_mul_of_nonneg_left hE hcard
  nlinarith only [hcs,h]

theorem contradiction_from_diagonal_state {ι : Type*} [Fintype ι]
    (P : ι → Matrix (a ⊕ b) (a ⊕ b) ℂ) (u : a ⊕ b → ℝ)
    (hP : ∀ i, (P i).IsHermitian ∧ P i*P i=P i)
    (hu : ∀ i, 0 ≤ u i) (hsep : ∀ i j, 1/6000 ≤ u (Sum.inl i)-u (Sum.inr j))
    (hpos : ∀ j : a, 1/6000 ≤ u (Sum.inl j))
    (hk : 0 < Fintype.card a) (hk' : Fintype.card a < 64)
    (htrace : weightedSq ((∑ i, P i)-((65/64:ℝ):ℂ) • 1) u ≤ 1600000/10^18)
    (hcomm : (∑ i, frobSq (P i*diagonal (Complex.ofReal ∘ u) -
        diagonal (Complex.ofReal ∘ u)*P i)) ≤ 19000000/10^18) : False := by
  let X : Matrix (a ⊕ b) (a ⊕ b) ℂ := ∑ i, P i
  let k := Fintype.card a
  have htrace' : weightedSq (X-((65/64:ℝ):ℂ) • 1) u ≤ 1600000/10^18 := htrace
  have hE := weighted_trace_le X u hu hpos (65/64) _ htrace'
  let d := X.toBlocks₁₁.trace.re-(k:ℝ)*(65/64)
  change d^2 ≤ (k:ℝ)*6000*(1600000/10^18) at hE
  have hk63 : (k:ℝ) ≤ 63 := by
    have hk'₀ : k≤63 := by dsimp [k]; omega
    exact_mod_cast hk'₀
  have hh := mul_le_mul_of_nonneg_right hk63 (show (0:ℝ)≤6000*(1600000/10^18) by norm_num)
  have hd : |d| ≤ (1000000:ℝ)/10^9 := by
    have habs : |d|^2=d^2 := sq_abs d
    by_contra! h
    nlinarith only [hE,hh,habs,mul_pos (show 0 < |d|-1000000/10^9 by linarith)
      (show 0 < |d|+1000000/10^9 by linarith [abs_nonneg d])]
  obtain ⟨z,hz⟩ := round_family_with_gap P u hP hsep
  have hsum : (∑ i, (P i).toBlocks₁₁.trace.re) = X.toBlocks₁₁.trace.re := by
    unfold X
    simp only [Matrix.trace,Matrix.diag,Matrix.toBlocks₁₁,Matrix.of_apply,
      Complex.re_sum,Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [hsum] at hz
  have hz' : |X.toBlocks₁₁.trace.re-(z:ℝ)| ≤ 1368000000000000/10^18 := by
    nlinarith only [hz,mul_le_mul_of_nonneg_left hcomm (show (0:ℝ)≤2*6000^2 by norm_num)]
  have hd' : |(k:ℝ)*(65/64)-X.toBlocks₁₁.trace.re| ≤ (1000000:ℝ)/10^9 := by
    rw [abs_sub_comm]
    exact hd
  have hbad := final_distance _ _ _ hd' hz'
  have hkpos : 0 < k := hk
  have hklt : k < 64 := hk'
  have hI : (65:ℤ)*(k:ℤ) - 64*z ≠ 0 := by omega
  have hI' : (1:ℤ) ≤ |(65:ℤ)*(k:ℤ)-64*z| := Int.one_le_abs hI
  have H : (1:ℝ) ≤ |(65:ℝ)*(k:ℝ)-64*(z:ℝ)| := by exact_mod_cast hI'
  rw [show (65:ℝ)*(k:ℝ)-64*(z:ℝ)=64*((k:ℝ)*(65/64)-z) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤64)] at H
  linarith only [H,hbad]

end FinalTrace

end DisproofGap
