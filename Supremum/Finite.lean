import Bridge
import WNone
import W3
import W4
import W5
import W6
import W7
import W8
import W9
import W10
import W11

namespace KimPark.Sharp
open KPWide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem sandwich : below f11 bNone = true := by decide +kernel

theorem finiteCounts (m n : ℕ) (hm : 3 ≤ m) (hn : n ≤ 1450) :
    1000 * B m m n < 2321 * F m n := by
  by_cases h : 11 ≤ m
  · exact high rowsNone rows11 sandwich m n h hn
  have cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low rows3 (by decide) (by decide) low3 n hn
  · exact low rows4 (by decide) (by decide) low4 n hn
  · exact low rows5 (by decide) (by decide) low5 n hn
  · exact low rows6 (by decide) (by decide) low6 n hn
  · exact low rows7 (by decide) (by decide) low7 n hn
  · exact low rows8 (by decide) (by decide) low8 n hn
  · exact low rows9 (by decide) (by decide) low9 n hn
  · exact low rows10 (by decide) (by decide) low10 n hn

theorem ratio_eq (m j : ℕ) :
    ratio m (j+1) = (B m m j : ℚ) / F m j := by
  simp only [ratio, treeCard, forestCard, Species.tree, KPLower.Z, Nat.add_sub_cancel, B, F]

theorem finiteUpper (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) (le : n ≤ 1451) :
    ratio m n < 2321/1000 := by
  cases n with
  | zero => omega
  | succ j =>
    rw [ratio_eq]
    have h := finiteCounts m j hm (by omega)
    have pos : (0 : ℚ) < F m j := by exact_mod_cast (show 0 < F m j by omega)
    rw [div_lt_div_iff₀ pos (by norm_num),mul_comm _ (1000 : ℚ)]
    exact_mod_cast h

theorem witnessLower : (23199 : ℚ)/10000 < ratio 1450 1451 := by
  rw [show 1451 = 1450+1 by rfl, ratio_eq]
  have h : 23199 * F 1450 1450 < 10000 * B 1450 1450 1450 := by
    change 23199 * forest 1450 < 10000 * groups 1450
    obtain ⟨a,b⟩ := decodeInf rowsNone 1450 le_rfl
    rw [a,b]
    exact witness
  have h' := finiteCounts 1450 1450 (by decide) le_rfl
  have pos : (0 : ℚ) < F 1450 1450 := by
    exact_mod_cast (show 0 < F 1450 1450 by omega)
  rw [div_lt_div_iff₀ (by norm_num) pos, mul_comm _ (10000 : ℚ)]
  exact_mod_cast h

end KimPark.Sharp
