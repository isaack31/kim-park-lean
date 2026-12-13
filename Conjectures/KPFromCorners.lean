import Conjectures.KPCorners

/-! No real estimates at intermediate arguments are required.
For the mixed moment the oblique estimate has room for 0.2 since
0.9 − 11·0.123/2 − 0.2 > 0. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1800000

theorem Corners.radial_bounds {b t e s : Weights} {η x a : ℝ} (c : Corners b t η)
    (l : 0.59 ≤ η) (r : η ≤ 0.622) (d : Along e t x) (h : x ∈ Icc 0 width)
    (u : Down s e (η-a)) (ha : a ≤ η) : Radial s a η (excess x) := by
  have p := sub_nonneg.mpr ha
  obtain ⟨px,qx⟩ := excess_range h
  obtain ⟨m,M,D,E,L,H,R,T⟩ := c.interpolate d h l
  obtain ⟨lo,lo₂,inc,dec,v⟩ := u.estimates
  have h3 : e.d₃ ≤ 10.59 := by linarith
  have k := moments_mono (u.mono p)
  have f : s.d₁*(1+η-a) ≤ 1+1.11*excess x := by linarith [u.slope p]
  have low := u.minimum p px qx r m E
  rw [sub_sub_cancel] at low
  obtain ⟨W,w,_⟩ := c.radial
  refine ⟨k.1.trans M,f,low.1,?_,?_,?_,?_,c.edge d h l u,?_⟩
  · intro eq
    exact ⟨by linarith [(low.2 eq).1],(low.2 eq).2⟩
  · intro bot
    exact leading_positive p (c.inner_le d h) (d.upper h) u w c.frontLo c.frontHi
      (exp_lt_one_iff.mpr (by linarith)) (exp_le_exp.mpr (by linarith))
  · intro near
    obtain ⟨_,q,e⟩ := c.pair
    exact pair_positive (by linarith) (c.inner_le d h) u q e
  · intro near
    have low1 : 0.73 ≤ s.d₁ := by linarith only [D,px,lo,near,mul_le_mul_of_nonneg_left H p]
    have low2 : 0 < s.d₂ := by linarith only [L,lo₂,near,mul_le_mul_of_nonneg_left h3 p]
    obtain ⟨V,sm,cap⟩ := c.mixed
    have le (i : Idx) : s.p i*i.2*i.1 ≤ t.p i*i.2*i.1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((u.mono p i).trans (d.upper h i)) (by positivity)) (by positivity)
    obtain ⟨z,sz,cz⟩ := bounded_mass (g := fun i => s.p i*i.2*i.1) sm
      (fun i => by have := s.nonneg i; positivity) le
    exact ⟨by linarith,low2,u.third p (by linarith),u.fourth p T,⟨z,sz,by linarith⟩⟩
  · intro steep
    have w := mul_le_mul_of_nonneg_left steep p
    have sh : η-a ≤ 0.01998 := by linarith only [f,w,steep,qx]
    have ds : 2.2 ≤ s.d₂ := by linarith only [L,lo₂,sh,mul_le_mul_of_nonneg_left h3 p]
    have lower : 0.55*excess x-1.11*excess x*(η-a) ≤ s.M-a := by
      have g := mul_le_mul_of_nonneg_left (add_one_le_exp (-(η-a))) (show 0 ≤ e.d₁ by linarith)
      linarith [mul_le_mul_of_nonneg_right E p]
    exact ⟨by linarith only [inc,E,steep,mul_le_mul_of_nonneg_left ds p],
      ds,k.2.2.1.trans H,lower,by linarith only [dec,w,M]⟩

theorem CornerData.moments {m : ℕ} {r η : ℝ} (c : CornerData m r η) :
    MomentData m r η := by
  obtain ⟨b,t,g,edges⟩ := c.coefficients
  refine ⟨c.positive,c.small,c.low,c.high,?_⟩
  intro x h a ha
  obtain ⟨e,d⟩ := along_exists t h.2
  obtain ⟨s,u⟩ := down_exists e (sub_nonneg.mpr ha)
  exact ⟨s,d.down_gen h.2 u ha g,edges.radial_bounds c.low c.high d h u ha⟩

end KimPark.Sharp
