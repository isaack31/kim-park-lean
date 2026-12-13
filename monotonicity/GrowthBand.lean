import Conjectures.KPPointTests

/-! The radial secants at 0.99 and 1.018 enclose the entire slit.
The two auxiliary numbers l and v bound b²/δ on a single rectangle. -/
noncomputable section
namespace KimPark.Increment
open Real Set KimPark.Sharp KimPark.Sharp.Cert
set_option maxHeartbeats 2400000

structure Band (e : Weights) (η δ l v : ℝ) : Prop where
  left : 0.471 ≤ l
  right : v ≤ 0.582
  pos : 0 < v
  massLo : (0.0111 + l*e.d₂/2)*δ ≤ e.M-η
  massHi : e.M-η ≤ v*(e.d₂/2-0.005*e.d₃-0.000625*e.d₄)*δ
  slopeLo : (0.08*e.d₂+v*e.d₃/6)*δ ≤ e.d₁-1
  slopeHi : e.d₁-1 ≤ (0.20*(e.d₂-0.01*e.d₃)+l*(e.d₃/6-e.d₄/150))*δ

structure Profile (m : ℕ) (r η : ℝ) : Prop where
  data : RealData m r η
  rows : ∃ b t : Weights, Generates m r width η t ∧ Corners b t η ∧
    ∀ x ∈ Icc 0 width, ∀ e, Along e t x → ∃ l v, Band e η (excess x) l v

/-- Slopes of positive monomials increase to the right of one. -/
private lemma forward {δ : ℝ} (p : 0 ≤ δ) (k : ℕ) :
    (1-0.99^k)*δ ≤ 0.01*((1+δ)^k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have a : (0.99:ℝ)^k ≤ (1+δ)^k := pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith only [ih,mul_le_mul_of_nonneg_right a p]

private lemma backward {b t e z : Weights} {x : ℝ} (d : Along e t x)
    (base : Along b t 0) (h : x ∈ Icc 0 width) (g : ∀ i, z.p i = b.p i*0.99^(i.1+1)) :
    (b.M-z.M)*excess x ≤ 0.01*(e.M-b.M) ∧
    (b.d₁-z.d₁)*excess x ≤ 0.01*(e.d₁-b.d₁) := by
  have cmp (i : Idx) : (b.p i-z.p i)*excess x ≤ 0.01*(e.p i-b.p i) := by
    rw [g i,d.from_base base i,show (i.1:ℝ)+1 = ↑(i.1+1) by simp,exp_nat_mul,
      show exp x = 1+excess x by unfold excess; ring]
    have := b.nonneg i
    linear_combination b.p i * forward (excess_range h).1 (i.1+1)
  refine ⟨hasSum_le cmp ((b.mass.sub z.mass).mul_right _) ((e.mass.sub b.mass).mul_left _),
    hasSum_le ?_ ((b.m1.sub z.m1).mul_right _) ((e.m1.sub b.m1).mul_left _)⟩
  intro i
  linear_combination (i.2:ℝ)*cmp i

private lemma compare {m : ℕ} {a b c d : ℝ} (p : 0 < a) (q : b ≤ 0.25)
    (r : a ≤ b) (y : c ≤ d) :
    val m a c 0 ≤ val m b d 0 ∧ val m a c 1 ≤ val m b d 1 ∧
    val m a c 2 ≤ val m b d 2 ∧ val m a c 3 ≤ val m b d 3 ∧ val m a c 4 ≤ val m b d 4 := by
  obtain ⟨t,g⟩ := exists_row m (p.trans_le r) q d
  obtain ⟨u,f,h⟩ := g.smaller p r y
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := f.exact
  obtain ⟨b₀,b₁,b₂,b₃,b₄⟩ := g.exact
  simpa only [a₀,a₁,a₂,a₃,a₄,b₀,b₁,b₂,b₃,b₄] using moments_mono h

/-- All numerical input for the sharpened proof, in addition to FiniteTests. -/
theorem profile_of_tests {m : ℕ} {a b c d l v : ℝ} (h : FiniteTests m a b c d)
    (ll : 0.471 ≤ l) (vv : v ≤ 0.582) (pv : 0 < v)
    (ml : 0.0111+l*val m (b*1.018) d 2/2 ≤ 100*(c-val m (b*0.99) d 0))
    (mh : val m (b*1.018) d 0-c ≤ 0.018*v*
      (val m a c 2/2-0.005*val m (b*1.018) d 3-0.000625*val m (b*1.018) d 4))
    (sl : 0.08*val m (b*1.018) d 2+v*val m (b*1.018) d 3/6 ≤
      100*(1-val m (b*0.99) d 1))
    (sh : val m (b*1.018) d 1-1 ≤ 0.018*
      (0.20*(val m a c 2-0.01*val m (b*1.018) d 3)+
        l*(val m a c 3/6-val m (b*1.018) d 4/150))) :
    ∃ r η, Profile m r η := by
  obtain ⟨r,hr,η,hη,b₀,t,g,f,corn⟩ := h.located
  have data : CornerData m r η :=
    ⟨g.pos,g.small,h.low.trans hη.1,hη.2.trans h.high,b₀,t,f.outer,corn⟩
  refine ⟨r,η,data.moments.realData,b₀,t,f.outer,corn,?_⟩
  obtain ⟨z,zr,zp⟩ := g.scales (q := 0.99) (by norm_num) (by norm_num)
  have pl : 0 < l := by linarith
  have lo := compare (m := m) h.positive g.small hr.1 hη.1
  have hi := compare (m := m) f.pos (show b*1.018 ≤ 0.25 by linarith [h.small])
    (by linarith [hr.2]) hη.2
  have inner := compare (m := m) zr.pos (show b*0.99 ≤ 0.25 by linarith [h.small])
    (by linarith [hr.2]) hη.2
  obtain ⟨_,_,p₂,p₃,_⟩ := g.exact
  obtain ⟨q₀,q₁,q₂,q₃,q₄⟩ := f.exact
  obtain ⟨z₀,z₁,_⟩ := zr.exact
  intro x hx e d'
  obtain ⟨a₀,a₁⟩ := backward d' corn.base hx zp
  obtain ⟨_,_,b₁,b₂⟩ := d'.interpolate hx corn.base
  rw [corn.critical] at a₀ b₁
  rw [corn.tangent] at a₁ b₂
  have dx := (excess_range hx).1
  obtain ⟨_,_,l₂,l₃,_⟩ := moments_mono (corn.inner_le d' hx)
  obtain ⟨_,_,u₂,u₃,u₄⟩ := moments_mono (d'.upper hx)
  have el := (lo.2.2.1.trans_eq p₂.symm).trans l₂
  have ej := (lo.2.2.2.1.trans_eq p₃.symm).trans l₃
  have eu := (u₂.trans_eq q₂).trans hi.2.2.1
  have ek := (u₃.trans_eq q₃).trans hi.2.2.2.1
  have ew := (u₄.trans_eq q₄).trans hi.2.2.2.2
  refine ⟨l,v,ll,vv,pv,?_,?_,?_,?_⟩
  · have aux : 0.0111 + l*e.d₂/2 ≤ 100*(η-z.M) := by
      linarith only [ml,hη.1,z₀,inner.1,mul_le_mul_of_nonneg_left eu pl.le]
    linarith only [a₀,mul_le_mul_of_nonneg_right aux dx]
  · have aux : t.M-η ≤ 0.018*v*(e.d₂/2-0.005*e.d₃-0.000625*e.d₄) := by
      linarith only [mh,hη.1,q₀,hi.1,mul_le_mul_of_nonneg_left el pv.le,
        mul_le_mul_of_nonneg_left ek pv.le,mul_le_mul_of_nonneg_left ew pv.le]
    linarith only [b₁,mul_le_mul_of_nonneg_right aux dx]
  · have aux : 0.08*e.d₂+v*e.d₃/6 ≤ 100*(1-z.d₁) := by
      linarith only [sl,z₁,inner.2.1,eu,mul_le_mul_of_nonneg_left ek pv.le]
    linarith only [a₁,mul_le_mul_of_nonneg_right aux dx]
  · have aux : t.d₁-1 ≤ 0.018*(0.20*(e.d₂-0.01*e.d₃)+l*(e.d₃/6-e.d₄/150)) := by
      linarith only [sh,q₁,hi.2.1,el,ek,mul_le_mul_of_nonneg_left ej pl.le,
        mul_le_mul_of_nonneg_left ew pl.le]
    linarith only [b₂,mul_le_mul_of_nonneg_right aux dx]

end KimPark.Increment
