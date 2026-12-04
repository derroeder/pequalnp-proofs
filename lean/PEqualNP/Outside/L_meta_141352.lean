import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709548531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
