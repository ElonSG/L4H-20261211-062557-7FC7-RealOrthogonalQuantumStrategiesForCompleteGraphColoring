import Mathlib
namespace LowWeight
noncomputable section

def harm (x y : ℝ) : ℝ := 2*x*y/(x+y)
def gain (r x y : ℝ) : ℝ := 2*r*harm x y-x*y

theorem hm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ harm x y ∧ harm x y ≤ (x+y)/2 ∧ harm x y*(x+y) = 2*x*y := by
  refine ⟨by unfold harm; positivity,?_⟩
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have x0 : x=0 := by linarith
    have y0 : y=0 := by linarith
    simp [harm,x0,y0]
  unfold harm
  refine ⟨(div_le_iff₀ h).mpr ?_,div_mul_cancel₀ _ h.ne'⟩
  nlinarith [sq_nonneg (x-y)]

theorem decomposition (r x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r^2-gain r x y = (r-harm x y)^2 + harm x y*((x+y)/2-harm x y) := by
  unfold gain; linarith only [(hm x y hx hy).2.2]

theorem gain_le (r x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gain r x y ≤ r^2 := by
  obtain ⟨a,b,_⟩ := hm x y hx hy
  linarith only [decomposition r x y hx hy, sq_nonneg (r-harm x y),
    mul_nonneg a (sub_nonneg.mpr b)]

theorem high (r x y : ℝ) (hr : r ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 16 ≤ x+y) :
    gain r x y ≤ -(x*y)/2 ∧ harm x y ≤ x*y/8 := by
  have h16 := hh
  have h := hm x y hx hy
  have g := mul_le_mul_of_nonneg_left h16 h.1
  unfold gain
  constructor <;> linarith only [h.2.2,g,mul_le_mul_of_nonneg_right hr h.1]

theorem low (r x y : ℝ) (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 16) (hy' : y ≤ 16) :
    (x-r)^2+(y-r)^2+(x+y-2*harm x y) ≤ 4096*(r^2-gain r x y) := by
  obtain ⟨a,b,c⟩ := hm x y hx hy
  let h := harm x y
  let d := (x+y)/2-h
  have hd : 0 ≤ d := sub_nonneg.mpr b
  have hd' : d ≤ 16 := by unfold d h; linarith
  have h0 : 0 ≤ h := a
  have diff : (x-y)^2 = 2*(x+y)*d := by
    unfold d h; linarith only [c]
  have bd : (x-y)^2 ≤ 64*d := by rw [diff]; nlinarith
  have u : (r-h)^2 ≤ r^2-gain r x y := by
    rw [decomposition r x y hx hy]
    exact le_add_of_nonneg_right (mul_nonneg a hd)
  have v : ((x+y)/2-r)^2 ≤ 2*d^2+2*(r-h)^2 := by
    unfold d; nlinarith [sq_nonneg ((x+y)/2-h+(r-h))]
  have fe : (x-r)^2+(y-r)^2=(x-y)^2/2+2*((x+y)/2-r)^2 := by ring
  have sharp : d ≤ 32*(r^2-gain r x y) := by
    rw [decomposition r x y hx hy]
    change d ≤ 32*((r-h)^2+h*d)
    rcases le_or_gt (1/4:ℝ) h with hp|hp
    · nlinarith [sq_nonneg (r-h)]
    nlinarith [mul_nonneg h0 hd, show 3/4 ≤ r-h by linarith]
  have dd : d^2 ≤ 16*d := by nlinarith
  have hh : x+y-2*harm x y=2*d := by unfold d h; ring
  linarith only [bd,u,v,fe,sharp,dd,hh,hd]

def cut (x y : ℝ) : ℝ := if x+y ≤ 16 then 1 else 0
def budget (r n x y : ℝ) : ℝ := r^2*(1-(x+y)/n+32/n)-gain r x y

theorem balance (r n x y : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 32 ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ n) (hy' : y ≤ n) :
    0 ≤ budget r n x y ∧
    (cut x y-(1-(x+y)/n))^2 ≤ budget r n x y ∧
    ((x-r)*cut x y)^2 + ((y-r)*cut x y)^2 +
        ((x+y)*(cut x y)^2-4*cut x y*harm x y+2*harm x y) ≤
        4096 * budget r n x y := by
  have npos : 0 < n := by linarith
  have r1 : 1 ≤ r^2 := by nlinarith
  have r2 : r^2 ≤ 4 := by nlinarith
  by_cases h : x+y ≤ 16
  · rw [cut,ite_eq_left h]
    have a : 0 ≤ (x+y)/n := by positivity
    have b : (x+y)/n ≤ 1 := (div_le_iff₀ npos).mpr (by linarith)
    have c : 2*((x+y)/n) ≤ 32/n := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) npos.le
    have e : (x+y)/n + (r^2-gain r x y) ≤ budget r n x y := by
      unfold budget
      nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg r)]
    have g := gain_le r x y hx hy
    have u := low r x y hr hx hy (by linarith) (by linarith)
    refine ⟨by linarith,?_,?_⟩
    · nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
    linarith only [u,e,a]
  rw [cut,ite_eq_right h]
  obtain ⟨g,z⟩ := high r x y hr' hx hy (by linarith)
  have w : 0 ≤ x*y := mul_nonneg hx hy
  have a : 0 ≤ (x+y)/n := by positivity
  have b : (x+y)/n ≤ 2 := (div_le_iff₀ npos).mpr (by linarith)
  have e : r^2*(1-(x+y)/n)+x*y/4 ≥ (1-(x+y)/n)^2 := by
    rcases le_total ((x+y)/n) 1 with hu|hu
    · nlinarith [mul_nonneg a (sub_nonneg.mpr hu)]
    have f : ((x+y)/n-1)*n^2 ≤ x*y := by
      rw [sub_mul, sq n, ← mul_assoc,div_mul_cancel₀ _ npos.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
    have v := mul_le_mul_of_nonneg_left (show 20 ≤ n^2 by nlinarith)
      (sub_nonneg.mpr hu)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr b)]
  have u : (1-(x+y)/n)^2 + x*y/4 ≤ budget r n x y := by
    unfold budget
    linarith only [g,e,show 0 ≤ r^2*(32/n) by positivity]
  have ss := sq_nonneg (1-(x+y)/n)
  refine ⟨by linarith,?_,?_⟩ <;> linarith only [ss,u,w,z]

lemma split (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u v : ℝ, u+v=1 ∧ 2*(x*u^2+y*v^2)=harm x y ∧
      x*(cut x y-2*u)^2 + y*(cut x y-2*v)^2 =
      (x+y)*(cut x y)^2-4*cut x y*harm x y+2*harm x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have x0 : x=0 := by linarith
    have y0 : y=0 := by linarith
    exact ⟨1,0,by simp [harm,x0,y0]⟩
  refine ⟨y/(x+y),x/(x+y),?_,?_,?_⟩
  · rw [← add_div,add_comm y x,div_self h.ne']
  · unfold harm; field_simp; ring
  · unfold harm; field_simp; ring
end
end LowWeight
