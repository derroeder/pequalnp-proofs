import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143618 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130475289395392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 2]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
