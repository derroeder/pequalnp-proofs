import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999652893687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
