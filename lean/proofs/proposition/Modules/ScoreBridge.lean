import MeasurementBridge

noncomputable section

namespace LW
open Matrix

variable {n d e : ℕ}

def frozenWin (S : Mat d e) (A : Fin n → CMat d) (B : Fin n → CMat e)
    (colorA : Fin n → Fin d → Fin 3) (colorB : Fin n → Fin e → Fin 3) (p : ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    (if x = y then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (∑ i : Fin d, ∑ j : Fin e,
        if (x = y) ↔ (colorA x i = colorB y j) then
          Complex.normSq (frozenAmplitude S (A x) (B y) i j)
        else 0)

private lemma sum_diagonal [AddCommMonoid α] (F : Fin n → Fin n → α) :
    (∑ x, ∑ y, if x = y then F x y else 0) = ∑ x, F x x := by
  simp

private lemma score_by_pairs (P : Fam n d) (R : Fam n e) (S : Mat d e) (r : ℝ) :
    score P R S r =
      2 * r * (∑ x, ∑ k, q (P k x * S * R k x)) -
        ∑ x, ∑ y, ∑ k, q (P k x * S * R k y) := by
  unfold score same total
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm (f := fun k x =>
    q (P k x * S * R k x)), Finset.sum_comm (f := fun k x => ∑ y, q (P k x * S * R k y))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma win_by_pairs (n : ℕ) (p r : ℝ) (c : Fin n → Fin n → ℝ)
    (hn : 2 ≤ n) (hr : p / (n : ℝ) + (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) * (2 * r)) :
    (∑ x, ∑ y, (if x = y then p / (n : ℝ) else (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (if x = y then c x y else 1 - c x y)) =
      1 - p + ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 * r * (∑ x, c x x) - ∑ x, ∑ y, c x y) := by
  let b : ℝ := (1 - p) / ((n : ℝ) * ((n : ℝ) - 1))
  have entry (x y : Fin n) :
      (if x = y then p / (n : ℝ) else b) * (if x = y then c x y else 1 - c x y) =
      b * (1 - c x y) + (if x = y then b * (2 * r * c x y - 1) else 0) := by
    by_cases h : x = y
    · simp only [h, ite_true]
      change p / (n : ℝ) + b = b * (2 * r) at hr
      have t := congrArg (fun z : ℝ => z * c y y) hr
      linarith only [t]
    · simp [h]
  change (∑ x, ∑ y, (if x = y then p / (n : ℝ) else b) *
      (if x = y then c x y else 1 - c x y)) = _
  simp only [entry, Finset.sum_add_distrib, sum_diagonal, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change b * _ + b * _ = 1 - p + b * _
  have hb : b * ((n : ℝ) * ((n : ℝ) - 1)) = 1 - p := by
    dsimp [b]
    exact div_mul_cancel₀ _ (mul_ne_zero hn0 hn1)
  linear_combination hb

theorem frozenWin_eq_score (S : Mat d e) (A : Fin n → CMat d) (B : Fin n → CMat e)
    (colorA : Fin n → Fin d → Fin 3) (colorB : Fin n → Fin e → Fin 3) (p r : ℝ)
    (hS : q S = 1) (hA : ∀ x, OrthonormalColumns (A x)) (hB : ∀ y, OrthonormalColumns (B y))
    (hn : 2 ≤ n) (hr : p / (n : ℝ) + (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) * (2 * r)) :
    frozenWin S A B colorA colorB p =
      1 - p + ((1 - p) / ((n : ℝ) * ((n : ℝ) - 1))) *
        score (fun k x => colorProjector (A x) (colorA x) k)
          (fun k y => (colorProjector (B y) (colorB y) k)ᵀ) S r := by
  let P : Fam n d := fun k x => colorProjector (A x) (colorA x) k
  let R : Fam n e := fun k y => (colorProjector (B y) (colorB y) k)ᵀ
  let c : Fin n → Fin n → ℝ := fun x y => ∑ k, q (P k x * S * R k y)
  have agree (x y : Fin n) :
      (∑ i, ∑ j, if colorA x i = colorB y j then
        Complex.normSq (frozenAmplitude S (A x) (B y) i j) else 0) = c x y :=
    frozenAgreement S (hA x) (hB y) (colorA x) (colorB y)
  have event (x y : Fin n) :
      (∑ i, ∑ j, if (x = y) ↔ (colorA x i = colorB y j) then
        Complex.normSq (frozenAmplitude S (A x) (B y) i j) else 0) =
        (if x = y then c x y else 1 - c x y) := by
    by_cases h : x = y
    · simpa only [h, ite_true, true_iff] using agree y y
    · simp only [h, ite_false, false_iff]
      rw [← agree x y, ← amplitude_norm S (hA x) (hB y) |>.trans hS]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h' : colorA x i = colorB y j <;> simp [h']
  unfold frozenWin
  simp only [event, score_by_pairs]
  exact win_by_pairs n p r c hn hr

end LW

