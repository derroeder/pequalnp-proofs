import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043230994004735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
