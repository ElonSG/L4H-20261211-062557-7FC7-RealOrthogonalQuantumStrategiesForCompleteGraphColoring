import Target
import Comparison

open LW

-- The measurements may be complex on both sides. The entropy condition alone
-- prevents a strategy from matching the value of the rank-64 simplex.
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let n : ℕ := 10^18
  have hn : 10^18 ≤ n := le_rfl
  have h2 : 2 ≤ n := by omega
  obtain ⟨hp,hp',_⟩ := bias_ok h2
  specialize h n 3 (bias n) (by decide) (by omega) hp hp'
  obtain ⟨a,b,S,A,B,c,d,⟨hs,ha,hb⟩,⟨t,w,L,R,hw,h1,hl,hr,hdec,hent⟩,_,_,opt⟩ := h
  have hs' : q (Matrix.of S) = 1 := (formula _).trans hs
  have he : -(∑ i, w i*Real.log (w i))/Real.log 2 ≤ Real.log 3/Real.log 2 := by
    simpa only [Nat.cast_ofNat] using hent.le
  obtain ⟨V,hv,hvs⟩ := extract (Matrix.of S) (Matrix.of L) (Matrix.of R) w hw h1 hl hr hdec he
  obtain ⟨F,G,f,g,hf,hg,hwin⟩ := beats hn (Matrix.of S) (fun i => Matrix.of (A i))
    (fun i => Matrix.of (B i)) c d hs' ha hb V hv hvs
  have hs0 := (formula Simplex.S).symm.trans Simplex.normal
  exact (not_le.mpr hwin) (opt 65 65 Simplex.S F G f g ⟨hs0,hf,hg⟩)
