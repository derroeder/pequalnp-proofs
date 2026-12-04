import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709355004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [0]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
