import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738554676247290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
