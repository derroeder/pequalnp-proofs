import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424226075567456255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
