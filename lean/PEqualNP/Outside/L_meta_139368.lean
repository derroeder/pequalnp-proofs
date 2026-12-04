import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67818908009165040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 2]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
