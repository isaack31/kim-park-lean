import Growth

/-! The two reciprocal corrections approach the limiting ratio from opposite
sides. For the unrestricted palette the coefficient obstruction identifies
that limit with the supremum over all finite palettes. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp Filter Topology
set_option maxHeartbeats 900000

theorem gap_of_lub {q : ℕ → ℝ} {C : ℝ}
    (inc : ∀ n : ℕ, 2 ≤ n →
      1/100 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 20)
    (lub : IsLUB (q '' Ici 2) C) :
    Tendsto q atTop (𝓝 C) ∧ ∀ n : ℕ, 2 ≤ n →
      1/(100*(n:ℝ)) < C-q n ∧ C-q n < 20/((n:ℝ)-1) := by
  have up : StrictMonoOn q (Ici 2) := by
    apply strictMonoOn_of_lt_succ ordConnected_Ici
    intro n _ hn _
    exact sub_pos.mp (pos_of_mul_pos_right (lt_trans (by norm_num) (inc n hn).1)
      (sq_nonneg _))
  have lim : Tendsto q atTop (𝓝 C) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨_, ⟨j,hj,rfl⟩, h, _⟩ := lub.exists_between ha
      filter_upwards [eventually_ge_atTop j] with k hk
      exact h.trans_le (up.monotoneOn hj (le_trans hj hk) hk)
    · intro a ha
      filter_upwards [eventually_ge_atTop 2] with k hk
      exact (lub.1 (mem_image_of_mem q hk)).trans_lt ha
  let lo (n : ℕ) := q n + (1/100)/(n:ℝ)
  let hi (n : ℕ) := q n + 20/((n:ℝ)-1)
  have lower : StrictMonoOn lo (Ici 2) := by
    apply strictMonoOn_of_lt_succ ordConnected_Ici
    intro n _ hn _
    change 2 ≤ n at hn
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have p : 0 < (n:ℝ) := by linarith
    have b : (1/100)/(n:ℝ) - (1/100)/((n:ℝ)+1) ≤ (1/100)/(n:ℝ)^2 := by
      field_simp
      linarith
    have t := (div_lt_iff₀' (by positivity : 0 < (n:ℝ)^2)).2 (inc n hn).1
    change lo n < lo (n+1)
    simp only [lo, Nat.cast_add, Nat.cast_one]
    linarith
  have upper : StrictAntiOn hi (Ici 2) := by
    apply strictAntiOn_of_succ_lt ordConnected_Ici
    intro n _ hn _
    change 2 ≤ n at hn
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have p : 0 < (n:ℝ) := by linarith
    have r : 0 < (n:ℝ)-1 := by linarith
    have b : 20/(n:ℝ)^2 ≤ 20/((n:ℝ)-1) - 20/(n:ℝ) := by
      field_simp
      linarith
    have t := (lt_div_iff₀' (by positivity : 0 < (n:ℝ)^2)).2 (inc n hn).2
    change hi (n+1) < hi n
    simp only [hi, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith
  have limLo : Tendsto lo atTop (𝓝 C) := by
    simpa only [add_zero] using lim.add (tendsto_const_div_atTop_nhds_zero_nat (1/100))
  refine ⟨lim, ?_⟩
  intro n hn
  have hs : n+1 ∈ Ici 2 := le_trans hn (Nat.le_succ n)
  constructor
  · have step := lower hn hs (Nat.lt_succ_self n)
    have tail : lo (n+1) ≤ C := by
      apply ge_of_tendsto limLo
      filter_upwards [eventually_ge_atTop (n+1)] with k hk
      exact lower.monotoneOn hs (le_trans hs hk) hk
    have t := step.trans_le tail
    dsimp [lo] at t
    rw [← div_div]
    linarith
  · have step := upper hn hs (Nat.lt_succ_self n)
    have tail : C ≤ hi (n+1) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop (n+1)] with k hk
      have h : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have p : 0 < (k:ℝ)-1 := by linarith
      exact le_trans (show q k ≤ hi k from le_add_of_nonneg_right (by positivity))
        (upper.antitoneOn hs (le_trans hs hk) hk)
    have t := tail.trans_lt step
    dsimp [hi] at t
    linarith

/-- A bound for the unrestricted ratios from order two already bounds
every coefficient of the unrestricted group series. -/
theorem unrestricted_lub :
    IsLUB (unrestrictedRatio '' Ici 2) (sSup ratios) := by
  constructor
  · rintro _ ⟨n,_,rfl⟩
    exact (unrestricted_strict (n-1)).le
  intro c hc
  obtain ⟨ρ,ξ,b,u,_,_,lub,_,_,_⟩ := KimPark.Sharp.sharp
  have ne : ratios.Nonempty := ⟨_,3,1,by decide,by decide,rfl⟩
  have pr : 0 < ρ := by linarith [b.left]
  have sm : HasSum (mass ρ) (1/(ρ*exp ξ)) := by
    have h := u.trees.mul_right (1/ρ)
    rw [exp_neg, show (exp ξ)⁻¹*(1/ρ) = 1/(ρ*exp ξ) by field_simp] at h
    apply h.congr_fun
    intro j
    unfold mass
    rw [pow_succ]
    field_simp
  rw [lub.csSup_eq ne, ← sm.tsum_eq]
  apply obstruction pr sm.summable
  intro j
  have pos := posF (max 3 j) j (le_max_left _ _)
  rw [(diagonal (max 3 j) j (le_max_right _ _)).1] at pos
  have bound : unrestrictedRatio (j+1) ≤ c := by
    by_cases h : 2 ≤ j+1
    · exact hc (mem_image_of_mem unrestrictedRatio h)
    · have eq : j+1 = 1 := by omega
      rw [eq, unrestricted_initial.1, ← unrestricted_initial.2]
      exact hc (mem_image_of_mem unrestrictedRatio (le_refl 2))
  simp only [unrestrictedRatio, Nat.add_sub_cancel] at bound
  exact (div_le_iff₀ pos).mp bound

theorem unrestricted_limit :
    Tendsto unrestrictedRatio atTop (𝓝 (sSup ratios)) ∧ ∀ n : ℕ, 2 ≤ n →
      1/(100*(n:ℝ)) < sSup ratios - unrestrictedRatio n ∧
      sSup ratios - unrestrictedRatio n < 20/((n:ℝ)-1) :=
  gap_of_lub unrestricted_growth unrestricted_lub

end KimPark.Increment
