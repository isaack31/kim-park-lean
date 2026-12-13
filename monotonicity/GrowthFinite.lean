import GMix
import GrowthBridge
import GW0
import GW3
import GW4
import GW5
import GW6
import GW7
import GW8
import GW9
import GW10
import GW11
import GW12
import GW13
import GW14
import GW15
import GW16
import GW17
import GW18

/-! Exact comparisons for 2 ≤ n ≤ 2200. Fifteen single palettes and a
single mixed comparison cover all finite m ≥ 3. -/


namespace KimPark.Increment
open KPGrowthWide

theorem finite_cases (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) (hu : n ≤ 2200) :
    Growth m n := by
  by_cases h : 18 ≤ m
  · exact mixedInc rows0 rows18 testedMixed m n h hn hu
  interval_cases m
  · exact finiteInc rows3 (by decide) (by decide) inc3 n hn hu
  · exact finiteInc rows4 (by decide) (by decide) inc4 n hn hu
  · exact finiteInc rows5 (by decide) (by decide) inc5 n hn hu
  · exact finiteInc rows6 (by decide) (by decide) inc6 n hn hu
  · exact finiteInc rows7 (by decide) (by decide) inc7 n hn hu
  · exact finiteInc rows8 (by decide) (by decide) inc8 n hn hu
  · exact finiteInc rows9 (by decide) (by decide) inc9 n hn hu
  · exact finiteInc rows10 (by decide) (by decide) inc10 n hn hu
  · exact finiteInc rows11 (by decide) (by decide) inc11 n hn hu
  · exact finiteInc rows12 (by decide) (by decide) inc12 n hn hu
  · exact finiteInc rows13 (by decide) (by decide) inc13 n hn hu
  · exact finiteInc rows14 (by decide) (by decide) inc14 n hn hu
  · exact finiteInc rows15 (by decide) (by decide) inc15 n hn hu
  · exact finiteInc rows16 (by decide) (by decide) inc16 n hn hu
  · exact finiteInc rows17 (by decide) (by decide) inc17 n hn hu

theorem classify {m n : ℕ} (h : Growth m n) :
    25/42 ≤ changeAt m n ∧ changeAt m n ≤ 480/133 ∧
    (changeAt m n = 25/42 ↔ m = 4 ∧ n = 5) ∧
    (changeAt m n = 480/133 ↔ m = 4 ∧ n = 6) := by
  rcases h with ⟨rfl,rfl|rfl⟩|⟨x,y⟩
  · norm_num [four.1]
  · norm_num [four.2]
  refine ⟨x.le,y.le,⟨fun e => (x.ne' e).elim,?_⟩,⟨fun e => (y.ne e).elim,?_⟩⟩
  · rintro ⟨rfl,rfl⟩; exact four.1
  · rintro ⟨rfl,rfl⟩; exact four.2

theorem finite_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) (hu : n ≤ 2200) :
    (1:ℝ)/100 < (n:ℝ)^2 * ((KimPark.ratio m (n+1):ℝ) - (KimPark.ratio m n:ℝ)) ∧
    (n:ℝ)^2 * ((KimPark.ratio m (n+1):ℝ) - (KimPark.ratio m n:ℝ)) < 20 := by
  obtain ⟨hl,hu',_⟩ := classify (finite_cases m n hm hn hu)
  exact ⟨lt_of_lt_of_le (by norm_num) hl,lt_of_le_of_lt hu' (by norm_num)⟩

#print axioms finite_growth
end KimPark.Increment
