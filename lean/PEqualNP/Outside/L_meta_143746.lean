import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143746 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178669457735417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
