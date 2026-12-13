import GrowthBand
import GrowthCut

/-! On the positive slit the real equation controls the height squared.
The imaginary equation then controls the displacement of the real part.
Only four moments of the positive expansion are used. -/
noncomputable section
namespace KimPark.Increment
open Real Set KimPark.Sharp
set_option maxHeartbeats 2300000

private lemma sine_fifth {x : ℝ} (p : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  rcases p.eq_or_lt with rfl|hp
  · simp
  have hd (t : ℝ) := (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
    (((hasDerivAt_id' t).pow 5).div_const 120)).sub (hasDerivAt_sin t)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ _ hp
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  norm_num at eq
  have hh : 0 ≤ (1-3*t^2/6+5*t^4/120)-cos t := by linarith only [cosine_deficit ht.1.le]
  rw [eq_div_iff hp.ne'] at eq
  linarith only [eq,mul_nonneg hh hp.le]

private lemma sine_fourth {x : ℝ} (p : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^4/24 := by
  rcases le_total x 4 with h|h
  · linarith only [sine_fifth p,mul_le_mul_of_nonneg_right h (pow_nonneg p 4),pow_nonneg p 4]
  · linarith only [Real.sin_le p,mul_le_mul_of_nonneg_right h (pow_nonneg p 3)]

private lemma axis_cubic {f : ℂ → ℂ} {y : ℂ} (s : Spectrum f y.re 0)
    (fix : f y = y) (p : 0 < y.im) :
    (s.d₃/6 - s.d₄*y.im/24)*y.im^2 ≤ s.d₁-1 ∧ s.d₁-1 ≤ s.d₃*y.im^2/6 := by
  have h := s.imagPart (y := y) rfl
  rw [fix] at h
  have l := hasSum_le (f := fun i : Idx => s.p i*i.2*y.im-s.p i*(i.2:ℝ)^3*(y.im^3/6))
    (fun i => by
      simp only [phase,mul_zero,zero_add]
      have := s.nonneg i
      linear_combination s.p i * sine_lower (show 0 ≤ (i.2:ℝ)*y.im by positivity))
    ((s.m1.mul_right y.im).sub (s.m3.mul_right (y.im^3/6))) h
  have u := hasSum_le (fun i => by
      simp only [phase,mul_zero,zero_add]
      have := s.nonneg i
      linear_combination s.p i * sine_fourth (show 0 ≤ (i.2:ℝ)*y.im by positivity))
    h (((s.m1.mul_right y.im).sub (s.m3.mul_right (y.im^3/6))).add (s.m4.mul_right (y.im^4/24)))
  constructor <;> apply le_of_mul_le_mul_right _ p <;> linarith only [l,u]

private lemma nonneg_moments (e : Weights) :
    0 ≤ e.d₃ ∧ 0 ≤ e.d₄ ∧ e.d₂ ≤ e.d₃ := by
  refine ⟨e.m3.nonneg (fun i => by have := e.nonneg i; positivity),
    e.m4.nonneg (fun i => by have := e.nonneg i; positivity),hasSum_le ?_ e.m2 e.m3⟩
  intro i
  apply mul_le_mul_of_nonneg_left _ (e.nonneg i)
  by_cases z : i.2 = 0
  · simp [z]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ i.2 by omega)) (by decide)

private lemma down_third {s e : Weights} {h : ℝ} (d : Down s e h) :
    e.d₃-h*e.d₄ ≤ s.d₃ := by
  refine hasSum_le ?_ (e.m3.sub (e.m4.mul_left h)) s.m3
  intro i
  rw [d i]
  have := e.nonneg i
  linear_combination (e.p i*(i.2:ℝ)^3)*add_one_le_exp (-(i.2:ℝ)*h)

private theorem lip_box {e s : Weights} {η a b δ l v : ℝ}
    (band : Band e η δ l v) (d : Down s e (η-a))
    (p : 0 < δ) (pb : 0 < b) (ha : a ≤ η) (hh : η-a ≤ 0.01) (hb : b ≤ 0.12)
    (slope : 1 ≤ s.d₁) (cap : e.d₁ ≤ 1+1.11*δ)
    (l₂ : 2.43 ≤ e.d₂) (h₃ : e.d₃ ≤ 3.53*e.d₂) (h₄ : e.d₄ ≤ 16*e.d₂)
    (cosl : s.d₂*(b^2/2)-s.d₄*(b^4/24) ≤ s.M-a) (cosh : s.M-a ≤ s.d₂*(b^2/2))
    (sinl : (s.d₃/6-s.d₄*b/24)*b^2 ≤ s.d₁-1) (sinh : s.d₁-1 ≤ s.d₃*b^2/6) :
    0.471*δ ≤ b^2 ∧ b^2 ≤ 0.582*δ ∧ 0.08*δ ≤ η-a ∧ η-a ≤ 0.20*δ := by
  have h := sub_nonneg.mpr ha
  obtain ⟨dl,ds,di,dm,de⟩ := d.estimates
  obtain ⟨_,_,u₂,u₃,u₄⟩ := moments_mono (d.mono h)
  obtain ⟨p₃,p₄,d₃⟩ := nonneg_moments e
  have m : s.M-a ≤ e.M-η := by
    linarith only [dm,mul_le_mul_of_nonneg_left slope h]
  have m' : e.M-η-0.0111*δ ≤ s.M-a := by
    have pe : 0 ≤ e.d₁ := by linarith [di,mul_nonneg h (show 0 ≤ s.d₂ by
      linarith only [ds,l₂,h₃,mul_le_mul_of_nonneg_right hh p₃])]
    linarith only [de,mul_le_mul_of_nonneg_left (add_one_le_exp (-(η-a))) pe,
      mul_le_mul_of_nonneg_right cap h,mul_le_mul_of_nonneg_left hh p.le]
  have ds' : e.d₂-0.01*e.d₃ ≤ s.d₂ := by
    linarith only [ds,mul_le_mul_of_nonneg_right hh p₃]
  have bs : b^2 ≤ 0.015 := by nlinarith
  have bl : l*δ ≤ b^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < e.d₂ by linarith)
    linarith only [band.massLo,m',cosh,mul_le_mul_of_nonneg_right u₂ (sq_nonneg b)]
  have bu : b^2 ≤ v*δ := by
    apply le_of_mul_le_mul_right _
      (show 0 < e.d₂/2-0.005*e.d₃-0.000625*e.d₄ by linarith)
    linarith only [band.massHi,m,cosl,mul_le_mul_of_nonneg_right ds' (sq_nonneg b),
      mul_le_mul_of_nonneg_right u₄ (pow_nonneg pb.le 4),
      mul_le_mul_of_nonneg_left bs (mul_nonneg p₄ (sq_nonneg b))]
  refine ⟨(mul_le_mul_of_nonneg_right band.left p.le).trans bl,
    bu.trans (mul_le_mul_of_nonneg_right band.right p.le),?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < e.d₂ by linarith)
    linarith only [band.slopeLo,dl,sinh,mul_le_mul_of_nonneg_right u₃ (sq_nonneg b),
      mul_le_mul_of_nonneg_left bu p₃]
  · have c : e.d₃/6-e.d₄/150 ≤ s.d₃/6-s.d₄*b/24 := by
      linarith only [down_third d,mul_le_mul_of_nonneg_right hh p₄,
        mul_le_mul_of_nonneg_right u₄ pb.le,mul_le_mul_of_nonneg_left hb p₄]
    apply le_of_mul_le_mul_right _ (show 0 < e.d₂-0.01*e.d₃ by linarith)
    linarith only [band.slopeHi,di,sinl,mul_le_mul_of_nonneg_left ds' h,
      mul_le_mul_of_nonneg_right c (sq_nonneg b),
      mul_le_mul_of_nonneg_left bl (show 0 ≤ e.d₃/6-e.d₄/150 by linarith)]

structure FineJump (δ b J : ℝ) : Prop where
  lo : 0.686*√δ ≤ b
  hi : b ≤ 0.763*√δ
  low : 0.69*u δ*b ≤ J
  high : J ≤ 0.86*u δ*b

private lemma jump_from_box {δ b h J : ℝ} (p : 0 < δ) (q : δ ≤ 0.018) (pb : 0 < b)
    (bl : 0.471*δ ≤ b^2) (bu : b^2 ≤ 0.582*δ) (hl : 0.08*δ ≤ h) (hu : h ≤ 0.20*δ)
    (eq : J = (1+δ)*exp (-h)*sin b - b) : FineJump δ b J := by
  have sq := Real.sq_sqrt p.le
  have nn := Real.sqrt_nonneg δ
  have el : 1-0.20*δ ≤ exp (-h) := by linarith [add_one_le_exp (-h)]
  have eu : exp (-h) ≤ 1-0.079*δ := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos h)]
    have e : 1+0.08*δ ≤ exp h := by linarith [add_one_le_exp h]
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 1-0.079*δ by linarith),
      mul_le_mul_of_nonneg_left q p.le,p]
  have sl : b*(1-0.097*δ) ≤ sin b := by
    linarith only [sine_lower pb.le,mul_le_mul_of_nonneg_left bu pb.le]
  have su : sin b ≤ b*(1-0.078*δ) := by
    have z : b^2 ≤ 0.015 := by linarith
    linarith only [sine_fifth pb.le,mul_le_mul_of_nonneg_left z (pow_nonneg pb.le 3),
      mul_le_mul_of_nonneg_left bl pb.le,mul_pos pb p]
  have gl : 1+0.79*δ ≤ (1+δ)*exp (-h) := by
    linarith only [mul_le_mul_of_nonneg_left el (show 0 ≤ 1+δ by linarith),
      mul_le_mul_of_nonneg_left q p.le,p]
  have gu : (1+δ)*exp (-h) ≤ 1+0.921*δ := by
    linarith only [mul_le_mul_of_nonneg_left eu (show 0 ≤ 1+δ by linarith),sq_nonneg δ]
  have ul : u δ ≤ δ := by unfold u; rw [div_le_iff₀ (by linarith)]; nlinarith
  have uu : δ ≤ 1.018*u δ := by
    unfold u; rw [← mul_div_assoc,le_div_iff₀ (by linarith)]; nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [sq,p,bl,pb,nn]
  · nlinarith only [sq,p,bu,pb,nn]
  · have z := mul_le_mul gl sl (mul_nonneg pb.le (by linarith)) (by positivity)
    linarith only [z,eq,mul_le_mul_of_nonneg_left ul pb.le,mul_pos pb p,
      mul_le_mul_of_nonneg_left q (mul_pos pb p).le]
  · have z := mul_le_mul gu su ((mul_nonneg pb.le (by linarith)).trans sl) (by positivity)
    linarith only [z,eq,mul_le_mul_of_nonneg_left uu pb.le,mul_pos pb p,
      mul_nonneg pb.le (sq_nonneg δ)]

theorem Profile.jump {m : ℕ} {r η C δ : ℝ} (pr : Profile m r η) (bounds : Bounds m r η)
    (g : Branch (Phi m r) η) (h : δ ∈ Ioc (0:ℝ) 0.018) (hc : C*r*exp η = 1) :
    FineJump δ (-traceJump m r 0 g.Y δ) (traceJump m r C g.Y δ) := by
  let w : ℂ := ↑(log (1+δ))
  let y := g.Y w
  have p := h.1
  have q := h.2
  have hx : w.re ∈ Icc 0 width :=
    ⟨log_nonneg (by linarith),log_le_log (by linarith) (by linarith)⟩
  have hw : w ∈ KimPark.Sharp.upper := positive_band hx
  have eq : excess w.re = δ := by
    change exp (log (1+δ))-1 = δ
    rw [exp_log (by linarith : 0 < 1+δ)]
    ring
  have f : Phi m r w y = y := g.fixed w (upper_band hw)
  have hy : y.re ≤ η := (g.inside w hw).2.1
  let t := bounds.lip C g h
  have j : 0 < y.im := t.positive
  obtain ⟨hh,_,bs⟩ := lip_bounds p q t.positive t.derivative t.dlo t.dhi t.lo t.up t.coslo t.coshi
  change η-y.re ≤ 0.51*δ at hh
  change y.im^2 ≤ 0.8*δ at bs
  obtain ⟨b,v,gen,corn,all⟩ := pr.rows
  obtain ⟨e,along⟩ := along_exists v hx.2
  obtain ⟨l,u,band⟩ := all w.re hx e along
  obtain ⟨_,_,_,cap,l₂,_,h₃,h₄⟩ := corn.interpolate along hx bounds.low
  rw [eq] at band cap
  obtain ⟨s,down⟩ := down_exists e (sub_nonneg.mpr hy)
  have d := pr.data.series
  have val := (along.down_gen hx.2 down hy gen).wave_sum d.positive.le d.small hw
  have df : Differentiable ℂ (Phi m r w) :=
    fun z => (Phi_analytic m d.positive.le d.small (upper_band hw) z).curry_right.differentiableAt
  let a : Spectrum (Phi m r w) y.re 0 := ⟨s,val,vertical_sum s df val⟩
  have slope := a.axisSlope (y := y) rfl rfl j.le
  have cos := a.axisDeficit (y := y) rfl rfl j.le
  rw [f] at slope cos
  have sl : 1 ≤ s.d₁ := le_of_mul_le_mul_right (by rw [one_mul]; exact slope) j
  have sin := axis_cubic a f j
  obtain ⟨bl,bu,hl,hu⟩ := lip_box band down p j hy (by linarith) (by nlinarith)
    sl cap l₂ h₃ h₄ cos.1 cos.2 sin.1 sin.2
  have eh : -traceJump m r 0 g.Y δ = y.im := by
    rw [traceJump_eq m r 0 η g.Y p.le]; simp [y,w]
  rw [eh]
  apply jump_from_box p q j bl bu hl hu
  rw [traceJump_eq m r C η g.Y p.le, hc, one_mul]

end KimPark.Increment
