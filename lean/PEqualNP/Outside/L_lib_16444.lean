import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149031697595271304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [8]⟩, ⟨.and, [16, 15]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
