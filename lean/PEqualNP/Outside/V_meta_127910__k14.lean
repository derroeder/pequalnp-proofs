import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127910__k14
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1591483802437686806
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (15,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(85,3,[1,2],false),(51,3,[0,2],false),(15,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_2
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16]
def s1_QM : List Nat := [1,8,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xe0e0e0e0e0e0e0e,0x3232323232323232,0x5454545454545454]]
def s1_P_2 : List (List Nat) := [[0,1]]
def s1_d_2 : List (List Nat) := decS s1_W 1 [21555]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_2 2 [16]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_P_3 : List (List Nat) := [[3,1,0,2]]
def s1_d_3 : List (List Nat) := decS s1_W 7 [0x4610245132441304,0x9410284540241027,4128]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 1) (nx := s1_x_2) (decH s1_P_3 9 [5102567952]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := by decide +kernel
def s1_P_4 : List (List Nat) := [[1,2,0,5,3,4,7,6,8,9]]
def s1_d_4 : List (List Nat) := decS s1_W 3 [0x510244102413024]
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decH s1_P_4 27 [0x8306214732051401,2201490710609]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 3 = s1_d_4.length := by decide +kernel
def s1_P_5 : List (List Nat) := [[2,1,0,3,4,5]]
def s1_d_5 : List (List Nat) := decS s1_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 3) (nx := s1_x_4) (decH s1_P_5 9 [8944615728]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 161006143437275708
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,6,[1,2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,6,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,9],[0,1,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,512]
def s2_QM : List Nat := [1,2,64,128,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P_6 : List (List Nat) := [[0]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_6 1 [0]) s2_cfg (LevelN_nil true s2_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1932073721247308496
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (34952,3,[2,3],false) := mkSlice (w := 3) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (13056,3,[0,2],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(61680,3,[3,0,1],true),(34952,3,[2,3],false),(13056,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,64,128,512,2048,4096]
def s4_QM : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xa000a000a000a000,0x5f005f005f005f00,0xf500f500f500f500,0x50f050f050f050f0,0xaaa0aaa0aaa0aaa,0xa0aaa0aaa0aaa0aa,0xa0a0a0a0a0a0a0a],[0xf000f000f000f00]]
def s4_P_4 : List (List Nat) := [[1,2]]
def s4_d_4 : List (List Nat) := decS s4_W 10 [0x4520311952031095,0x2903152071452035,0x8506315520313952,0x3159520314952061,32]
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_4 3 [16]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 10 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[2,1,0,3,5,6,9,10,4,7,8,11,12]]
def s4_d_5 : List (List Nat) := decS s4_W 7 [0x1552031695203145,0x3152018420714203,138268987910]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 10) (nx := s4_x_4) (decH s4_P_5 67 [0x202125412180312,0x411923010212109,0x710101012506101,0x1239120270629132,2105376]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[1,2,3,4,5,6,7,8,9]]
def s4_d_6 : List (List Nat) := decS s4_W 1 [131860]
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 7) (nx := s4_x_5) (decH s4_P_6 15 [0x871601051014320]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 88947449870942524
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,256]
def s5_QM : List Nat := [1,2,64,128,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_6 : List (List Nat) := [[0]]
def s5_d_6 : List (List Nat) := decS s5_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_6 1 [0]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3238137542137097456
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (34952,3,[2,3],false) := mkSlice (w := 3) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(34952,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s7_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P_5 : List (List Nat) := [[1,2,0]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_5 6 [1052704]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (15,3,[0,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(15,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,16,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := decS s8_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 7668058320836127338
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (204,3,[0,2],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(204,3,[0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64]
def s9_QM : List Nat := [1,4,16,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_3 : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 502721979333871354
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(3855,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s10_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_5 : List (List Nat) := [[1,2,0]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_5 5 [65794]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (85,3,[1,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(85,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1934888513964743386
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (255,4,[1,0,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (13056,3,[0,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(255,4,[1,0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s12_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x3030303030303030]]
def s12_P_4 : List (List Nat) := [[0,3]]
def s12_d_4 : List (List Nat) := decS s12_W 3 [0x1064213055213045,2]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_4 3 [16]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[0,4,1,5,6,2]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decH s12_P_5 8 [88093200]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1880844493789993498
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (51,3,[0,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(51,3,[0,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16]
def s13_QM : List Nat := [1,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 89134710445091724
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1431655765,7,[4,1,3,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (858993459,7,[2,0,3,4],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (16711935,6,[0,4,1,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1431633920,6,[1,2,3],false) := mkSlice (w := 16) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (858980352,4,[2,0,3],false) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (5570645,4,[4,1,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (855651072,3,[4,2,0],true) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (251662080,3,[4,1,0],true) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (84213760,3,[1,3],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (11141120,3,[1,2],false) := mkSlice (w := 17) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (10485920,3,[1,4],false) := mkSlice (w := 5) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (538976288,3,[3,4],false) := mkSlice (w := 5) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1431655765,7,[4,1,3,2],false),(858993459,7,[2,0,3,4],false),(4294901760,7,[0,1,2,3],false),(16711935,6,[0,4,1,2],false),(2863311530,6,[1,2,3,4],false),(252645135,6,[1,0,3,4],false),(1431633920,6,[1,2,3],false),(21845,4,[1,3,2],false),(858980352,4,[2,0,3],false),(3855,4,[0,1,3],false),(5570645,4,[4,1,2],false),(855651072,3,[4,2,0],true),(251662080,3,[4,1,0],true),(84213760,3,[1,3],false),(11141120,3,[1,2],false),(10485920,3,[1,4],false),(538976288,3,[3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(1,[]),(15,[]),(6,[(1,0,2)]),(0,[(2,1,3)]),(1,[(2,1,2)]),(13,[]),(4,[]),(6,[(1,0,1)]),(5,[]),(10,[]),(1,[(3,2,3)]),(1,[(3,1,2)]),(2,[(1,1,3),(3,2,4)]),(1,[(0,2,3)]),(0,[(2,0,1),(1,2,4)]),(8,[]),(5,[(3,1,2)]),(6,[(1,1,2)]),(16,[]),(6,[(1,0,1),(1,0,2)]),(6,[(1,1,2),(1,0,2)]),(12,[]),(3,[]),(1,[(2,0,2)]),(1,[(0,0,2)]),(6,[(3,1,2),(1,0,2)]),(6,[(1,0,1),(1,2,3)]),(7,[]),(14,[]),(1,[(3,1,2),(0,2,3)]),(9,[]),(11,[]),(5,[(3,0,2)]),(0,[(0,0,3),(1,1,4),(3,2,5)]),(0,[(0,0,3),(1,2,4),(3,1,5)]),(1,[(0,1,2)]),(6,[(1,0,1),(1,0,2),(1,1,2)]),(1,[(0,0,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,7,8,9,11,13,15,18,19,20,21,24],[0,1,4,5,6,10,12,14,16,17,22,23,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,128,256,512,2048,8192,32768,262144,524288,1048576,2097152,16777216]
def s14_QM : List Nat := [1,2,16,32,64,1024,4096,16384,65536,131072,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 39 39 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfff00000fff00000,0x5544554455445544,0xfcfcfcfcfcfcfcfc,0xffcc0000ffcc0000,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xfcfcccccfcfccccc,0x5550555055505550,0xf0c0f0c0f0c0f0c0],[0xf0f00000f0f00000,0xfafafafafafafafa,0xf000f000f000f00,0xfffcfffcfffcfffc,0xff000000ff0000,0x5050505050505050,0xfff0ff00fff0ff00,0x3300330033003300,0x3333000033330000,0xf000f000f000f0,0xffcf0000ffcf0000,0xfc00cc00fc00cc00,0xfffcffccfffcffcc,0xfc00cc00fc00cc,0xfffc0000fffc0000,0x30003000300030],[0x33000000330000,0xf0f00000f0f0000,0xaaffaaaaaaffaaaa,0xf3f00000f3f0000,0x300330003003300,0xfafa0000fafa0000,0xdcdcdcdcdcdcdcdc,0xff50ff50ff50ff50,0xaabb0000aabb0000,0x3330333033303330,0xfafaaaaafafaaaaa,0xaaa0aaa0aaa0aaa0,0xfff00000fff0,0xfffcccccfffccccc,0xeeeeeeeeeeeeeeee,0xffaaffaaffaaffaa],[0xfcfc0000fcfc0000,0x3030303030303030,0xfcccfcccfcccfccc,0xff000000ff000000,0x3fc33cc03fc33cc,0x5574557455745574,0xf5f45544f5f45544,0xcffcc000cffcc,0xf3c0f3c0f3c0f3c,0xfac8fac8fac8fac8,0xffdcffdcffdcffdc,0xaf8caf8caf8caf8c,0xfffcff00fffcff00,0xffff5544ffff5544,0x5554555455545554,0xaabaaabaaabaaaba],[0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xaabbaaaaaabbaaaa,0xf3f03300f3f03300,0x3330330033303300,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee,0x3232323232323232,0xfa00fa00fa00fa,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0,0xaaff0000aaff0000,0xfc00fc00fc00fc,0x303000003030000],[0xff30ff30ff30ff30,0xcfcf0000cfcf0000,0xffeeffeeffeeffee,0xf3f0f3f0f3f0f3f0,0xccff0000ccff0000,0xf3f3f0f0f3f3f0f0,0xff33ff00ff33ff00,0xfff00000fff0000,0xf0000000f0000,0xccfcccfcccfcccfc,0xff0f0000ff0f0000,0xcfcccfcccfcccfcc,0xf0ff0000f0ff0000,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xffccccccffcccccc],[0xfff0f0f0fff0f0f0,0xccffccccccffcccc,0xf0fff0f0f0fff0f0,0x5500550055005500,0xf000f000f000f000]]
def s14_P_4 : List (List Nat) := []
def s14_d_4 : List (List Nat) := decS s14_W 1 [52448181]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_4 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[2,37,22,39,29,19]]
def s14_d_5 : List (List Nat) := decS s14_W 12 [0x6519094636509295,0x31208aa63120cb53,0x631db20531a12086,0x963104fb571204eb,0x35492a24631a1043,0x4ba4a633a2a2046,50]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decH s14_P_5 13 [902716495888897]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 12 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[2,22,19,29,31,3,32,6,27,20,21,18,39,40,36,28],[13,23,26,41,42,43,16,46,47,48,49,33,50,1,37,25],[10,30,44,45,34,35]]
def s14_d_6_0 : List (List Nat) := decS s14_W 60 [0x1ca20463510c2047,0x3512da4671890455,0x35ea204631c12046,0x67104c9531202c46,0x6365094535109229,0x1910924735109694,0x3c120465a1204535,0x2029996365202963,0x293963a912029635,0x20865120fa463120,0x90865120fa864c51,0x2087312086a63126,0x7a63191208635191,0x5963127908631208,0x47351240b635120,0x9046751204637512,0x9973651920473656,0x351204aa73519204,0x69048a73a9169046,0x12047351205c6351,0x4635a5120473a919,0x47351206c65a5120,0x3104396a631a5120,0x9043963191204397,0x492463511b206317,0x120463d952046351,0x8c047312047c633a,0x9c6351209a63512,0x4e9631ac20463512,0xb5312059f963d920,0x5953712059671202,28960]
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 12) (nx := s14_x_5) (decH s14_P_6 351 [0x1022923023052075,0x5132021320831202,0x91710139009430,0x1015a14904a08939,0x14602349097106a0,0xa121925916392190,0x18690a928099207,0x202350121013025,0x2102023532303235,0x50c931a90101b931,0x1313513101018a31,0x106320259103129a,0x910434d914010407,0x1210aa1401241022,0x6907999449191689,0x20250714e91207b9,0x8143130408347353,0x5048142410269104,0x2e91303f9c973202,72638205166854033,0x91040a1410913271,0x181191216019130,0x7910250151801868,0x632025320259107,0x202292323023601,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decS s14_W 11 [0x34b12046120593b5,0xd97120464b712046,0x31492a2047712045,0x2044a733a1492047,0x4ba7312044a63149,0x31204bc6314920]
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 12) (nx := s14_x_5) (decH s14_P_6 60 [0x6060104210108423,0x2a2701a140a24270,0x6503a104d92011a2,0x2a6053a0161ba021,1876482]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ s14_d_6_1)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 s14_l_6_1)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 71 = s14_d_6.length := by decide +kernel
def s14_P_7 : List (List Nat) := [[2,19,29,31,22,3,6,18,23,7,9,16,8,32,10,24],[28,1,38,103,0,11,12,14,25,33,5,43,48,67,88,40],[41,42,44,46,47,49,50,36,53,54,55,56,60,61,62,63],[64,65,66,68,69,70,71,72,74,75,77,82,83,13,84,85],[86,87,91,94,95,96,97,98,99,102,4,39,45,20,51,52],[57,58,59,21,73,76,27,78,79,80,81,89,90,92,93,15],[17,100,101,104,105,106,107,108,109]]
def s14_d_7_0 : List (List Nat) := decS s14_W 19 [0x31204cc635125b46,0x31204ec631204dc6,0x6189046351892047,0x204fc63189040a63,0x12da0461ca204531,0x1204c973ea120463,0xb1204736104c9635,0x10d63120400d6356,0x4631220d04631204,81136073963670816]
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 71) (nx := s14_x_6) (decH s14_P_7 178 [0x302012105080250,72517196878713101,0x2010101250616161,0x1202156a2640620d,0x26060126207a2070,0x120306a1321b9090,0x921913902a1398a,0xa0898a120212a9a0,94614131992838281,0x5915aa2017012141,0x5915912591254591,0x5810150910130201,0x321b909701709021,528945]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decS s14_W 20 [0x3610904635109246,0xa9120463109040a6,0x7b20473120450d63,0x60d6317b20463109,0x63109204b9731204,0x1280d046370d1204,0x5120296361048b63,0x20487390d5120473,0x3120853512086351,0x7365204636512047,890373130]
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 71) (nx := s14_x_6) (decH s14_P_7 250 [0xd4da0108ca3aba0,0x90301908013a0144,0x905050d301090506,0x310139069020306,0x60d3993909339302,0x203c939013901390,0x1304310304030320,0x9513043119161612,0x460bfa4559baea5d,0x591d905ea52b461b,0x170d250101051a4,0xd250101210150501,0x1010d90d90190d80,0x6b5b212404b403b4,0x7402028b0d9097b4,0x4184a1891019b050,0xab42340894040119,0x9189cb103afa15bb,0x6904014a0d4db18,0x3103449064024691,50]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decS s14_W 20 [0x5126904735204996,0x2046a73a95120473,0x4396351204397351,0x8a73512790473120,0x7351204b97351204,0x3191204635191204,0x12047a63512047a7,0xb0d04631a0d20463,0x4e9736204e96312,0x4631c0d204631279,0x361204f973d0d120]
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 71) (nx := s14_x_6) (decH s14_P_7 336 [0x505042eb100b1f91,0x4f908483b4046460,0xb4b0d2418940f9ca,0x1b4036430c43fbc,0x6901fb44a49c0d15,0x5f0de0d4d0d41c30,80260036768570628,0x32c434494b404646,0x4042034101010364,0x4c43c12c4010102b,0x56c455c01304c014,0x2990997c499158b4,0x4121d435a43488c4,0x31d0640153425c43,0x59c2529030c01546,0x449202525294c924,0x2e92e9da6b5b5342,0x3c1c30404ebdbe95,0x353e979454242954,0x7b454294241d5435,0x2932509035344945,0x209202301013c979,0xa050101023c9795,0x10990590a20a051d,0x9232903102ac00a2,0x29342961d2297927,0x7129131304372930,1930656705]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decS s14_W 20 [0x9b204631204f9997,0x204e0d6319b24531,0x120596361202b631,0x12040b6312059536,0x712047361204b973,0x3712046671204636,0xd6612043b6712045,0x31201d04631204f0,0x311d120463612046,0x31d204631221d046,49]
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 71) (nx := s14_x_6) (decH s14_P_7 210 [0xf93212321312931,0x8193238192606061,0x8381926060232383,0x902323263232323,0xfc2ecdc0150cc701,0x271d0bc2109b121,0x4904a1213131012,0x4927076204972049,0xeccc172020dc1734,0x37373181d30ab170,0xd10bb1790aa7a137,0x17a9073000d30391,0x1901a970150090fc,0x9701090702030690,0x183121810130360a,38633820463250]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := decS s14_W 12 [0x631492046311b205,0x1ab2790463d91204,0x1d1204631241d046,0x12046361d1204635,0x9a531209ab96371d,0x4631281d0463120,3248594]
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 71) (nx := s14_x_6) (decH s14_P_7 101 [0x9193920919b906c1,0x5ab1d0a1d19397c9,0x4919739e1dd1dc1d,0x32f1d4915a41ac8c,0xa93079a900d7019,0x9035606060616161,0x937015850303050e,0x9c109232323235a,0x2120232c932b90b9]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((((s14_d_7_0 ++ s14_d_7_1) ++ s14_d_7_2) ++ s14_d_7_3) ++ s14_d_7_4)
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) s14_l_7_2) s14_l_7_3) s14_l_7_4)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 91 = s14_d_7.length := by decide +kernel
def s14_P_8 : List (List Nat) := [[23,9,2,0,1,7,31,3,19,29,6,8,61,65,90,18],[112,39,43,44,45,50,51,52,58,59,60,66,69,75,76,77],[78,84,85,86,93,94,16,97,98,106,114,121,11,40,41,42],[46,47,48,49,53,54,55,56,57,62,63,64,67,68,70,71],[72,73,74,79,80,81,82,83,87,88,89,91,92,95,96,99],[100,101,102,103,104,105,107,108,109,110,111,113,115,24,116,117],[118,119,38,120,122,123,124,125,126,127,128,129]]
def s14_d_8 : List (List Nat) := decS s14_W 18 [0x318920463125b046,0x36b1204631204c96,0x109204631204a1d6,0x3512046312048b63,0x31204f9631204e96,0x3612046312b1d046,0x31204996312040a6,0x312048a631279046,0x31204b9631ab2046]
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 91) (nx := s14_x_7) (decH s14_P_8 481 [0x35b504b512894353,0x92329986b5483532,0x49b58b37b5023b9a,0xd9132c9853530ab1,0xb5123bb5482e9853,0x5fb3031eb04db53c,0x5272527832308353,0x1211a0a2f9414292,0x92292c1c00c39202,0x3c141871512a294,0x411981981984c171,0x9c999789461963a1,0xc8c57c756c35c70e,0x7a6a5a4a040f9479,0x78aecdccc39bc1ac,0x910d00dfcaa7049a,0xd070120d04070505,0x9caba0404092430,0xa0614940d6163092,0xa634340da59650dd,0x9172502192193fae,0x960140470d60d00,0xa980960180d07016,0xa0d52725290d32d9,0xa25a4a3a0a869b0d,0x2ea69c0d8439248b,0xd0b6921212101201,0x2311d01df0de0dd0,0x71b1421d17152779,0x1921b921921931d1,99525748635345313,0x1b0451d070506196,0xa0987a0809861d07,0x371d13092091010f,0xd13ca8a91d1481d1,0xd8422b31313160a1,0x1079c1d2027449b1,0x1d06263162329a83,0x302b301e1d0304d,0x9612d094602df1d3,0x30317922d6164095,0x63093baa0963b2a6,50727179]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 18 = s14_d_8.length := by decide +kernel
def s14_P_9 : List (List Nat) := [[0,1,39,40,41,42,43,44,45,46,47,48,49,50,51,52],[53,54,55,56]]
def s14_d_9 : List (List Nat) := decS s14_W 1 [3219525]
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 18) (nx := s14_x_8) (decH s14_P_9 23 [0x190987165430120,0x9989796959493929,169]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def s15_T : Nat := 16782920098433788136
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,128]
def s15_QM : List Nat := [1,2,4,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 3327647950551526958
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32]
def s16_QM : List Nat := [1,16,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s16_P_2 : List (List Nat) := []
def s16_d_2 : List (List Nat) := decS s16_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_2 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 175080107024450158
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (240,3,[0,1],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(240,3,[0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,512]
def s17_QM : List Nat := [1,16,128,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0x2222222222222222,0xcc00cc00cc00cc,0xffccffccffccffcc,0x4c4c4c4c4c4c4c4c,0xaa00aa00aa00aa,0x8888888888888888,0xec00ec00ec00ec,0xecececececececec,0xf0c0f0c0f0c0f0c0,0x5f4c5f4c5f4c5f4c,0xaa22aa22aa22aa22],[0xa2a0a2a0a2a0a2a,0xff88ff88ff88ff88,0x88008800880088,0xff22ff22ff22ff22,9570295239278626,0xffa0ffa0ffa0ffa0,0xcceecceecceeccee,0xcc44cc44cc44cc44,0x2a2a2a2a2a2a2a2a,0x8a8a8a8a8a8a8a8a,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0,0x3030303030303030]]
def s17_P_2 : List (List Nat) := []
def s17_d_2 : List (List Nat) := decS s17_W 2 [23978070675]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_2 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := by decide +kernel
def s17_P_3 : List (List Nat) := [[4,3]]
def s17_d_3 : List (List Nat) := decS s17_W 12 [0x485403945403854,0x3560940456470454,0x2594124294312294,0x9449126401694401,295]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decH s17_P_3 3 [1]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 12 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[2,0,1,6,7,8,13,3,4,5,12,9,10,11,14]]
def s17_d_4 : List (List Nat) := decS s17_W 29 [0x9589031250311955,0x1965703219503129,0x312b95a903125032,0x5095014540314550,0x5032565703255031,0x1245031285033912,0xc901245012485039,0x9125012465701245,0x126095031e92503d,0x503120a50312f953,0x912573126503121a,0x312695049124704]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 12) (nx := s17_x_3) (decH s17_P_4 51 [0x3504309827010201,0x9023902871290154,73501270406809872,1743850137089]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 29 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[2,0,1,3,28,5,9,6,7,10,11,12,13,14,20,21],[24,4,8,15,16,17,18,19,22,23,25,26,27,29,30,31]]
def s17_d_5 : List (List Nat) := decS s17_W 10 [0x2450312550312195,0x950122a401244031,0x24a50313a2503120,0x31265703125031]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 29) (nx := s17_x_4) (decH s17_P_5 102 [87946797783253283,0x9392919092369901,72339696274542852,0x695901920e9d9c91,0x202920a6f950202,0x2a210101011a2179,0x623a593970101010,0x498406a2545a4a40,293225]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 10 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[1,2,3,4,5,6,7,8,9,10,11,12]]
def s17_d_6 : List (List Nat) := decS s17_W 1 [12580]
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 10) (nx := s17_x_5) (decH s17_P_6 16 [0x9091870106154302,657]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 538751326117037946
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,6,[0,2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,6,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,8,9,10],[0,2,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,256,512,1024]
def s18_QM : List Nat := [1,4,128,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_6 : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_6 1 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 7957419012188434030
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (240,3,[0,1],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(240,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64]
def s19_QM : List Nat := [1,16,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 7 5 3 8 4681 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s19_P_3 : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decS s19_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3237011625050123500
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s20_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_4 : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_4 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 13017994337599436
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1431655765,7,[1,3,2,4],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (2290649224,4,[2,3,4],true) := mkSlice (w := 3) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(1431655765,7,[1,3,2,4],false),(2863311530,7,[1,2,3,4],false),(4042322160,7,[0,1,3,4],false),(16711935,5,[0,1,4,2],false),(2290649224,4,[2,3,4],true),(43690,4,[1,3,2],false),(50529027,4,[0,3,4],false),(16711680,3,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(3,[]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(2,[(1,1,3)]),(0,[(2,0,3)]),(1,[(2,0,3)]),(0,[(3,0,3)]),(2,[(3,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(0,[(2,1,3)]),(1,[(2,2,3)]),(0,[(3,1,3)]),(1,[(0,0,1),(1,2,4)]),(0,[(0,0,2),(1,1,4)]),(2,[(1,1,2)]),(0,[(0,0,2),(2,1,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(1,3,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(4,[]),(2,[(3,1,2)]),(0,[(2,0,1),(0,0,2)]),(0,[(0,0,2),(0,1,3)]),(2,[(0,2,3)]),(1,[(0,0,1),(1,2,3)]),(0,[(0,0,2),(1,1,3)]),(1,[(2,2,3),(0,0,1)]),(0,[(2,1,3),(0,0,2)]),(2,[(2,2,3)]),(0,[(3,1,3),(0,0,2)]),(2,[(3,2,3)]),(5,[]),(7,[]),(0,[(1,0,1),(3,3,4)]),(0,[(2,0,1),(1,1,3)]),(2,[(2,1,2)]),(0,[(3,0,1),(2,2,4)]),(0,[(0,0,3),(1,1,4)]),(2,[(0,1,3),(1,2,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(3,0,3),(1,1,4)]),(0,[(1,1,3),(0,0,4)]),(1,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(0,1,4)]),(0,[(1,1,3),(3,0,4)]),(6,[]),(3,[(0,1,3)]),(5,[(0,0,2)]),(0,[(0,0,2)]),(2,[(1,2,3),(3,1,4)]),(0,[(0,0,2),(1,1,4),(3,3,5)]),(0,[(0,0,2),(1,0,1)]),(0,[(2,0,1),(0,0,2),(1,1,3)]),(1,[(2,0,2),(0,0,1)]),(0,[(0,0,2),(0,1,3),(1,4,5)]),(2,[(0,2,3),(1,1,4)]),(0,[(0,0,2),(1,1,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(3,4,5)]),(0,[(0,0,2),(1,1,3),(3,4,5)]),(0,[(1,0,1),(0,2,4)]),(2,[(1,1,2),(2,3,4)]),(0,[(1,1,3),(3,0,4),(2,2,5)]),(0,[(1,1,3),(0,2,4)]),(1,[(1,2,3),(0,1,4)]),(0,[(1,1,3),(0,2,4),(2,0,5)]),(1,[(1,2,3),(0,1,4),(2,0,5)]),(0,[(2,0,1),(0,0,2),(1,1,3),(3,5,6)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,17,18,19,21],[0,1,4,5,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def s21_QM : List Nat := [1,2,16,32,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 83 83 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffccffccffccffcc,0xcc00cc00cc00cc,0xff000000ff0000,0xffffc0c0ffffc0c0,0xffc0ffc0ffc0ffc0,0x3f3f00003f3f0000,0x3f3f3f003f3f3f00,0x3f003f003f003f00,0x3333330033333300],[0xff000000ff00,0xf0c0f0c0f0c0f0c0,0xf0f0f000f0f0f000,0xff00c000ff00c0,0xc0c0ccc0c0c0ccc,0xffc0c0c0ffc0c0c0,0xff000000ff000000,0xcccc0000cccc,0xffffccccffffcccc,0xffffffc0ffffffc0,0xffc00000ffc0,0xffff3f00ffff3f00,0xff3fff00ff3fff00,0xc0c0c000c0c0c000,0xc0c0ffc0c0c0ffc0,0xc0ffc0c0c0ffc0c0],[0xc0c0c0f0c0c0c0f0,0xffffcc00ffffcc00,0xffcc0000ffcc,0xffff00ccffff00cc,0xc0f0c0f0c0f0c0f0,0xffff3300ffff3300,0xffccff00ffccff00,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc,0xff00ffccff00ffcc,0xc0c0f0f0c0c0f0f0,0xff33ff00ff33ff00,0xffccccccffcccccc,0xcccccc00cccccc,0xf0f0f000f0f0f0,0xcccccc00cccccc00],[0xcc00cc00cc00cc00,0x3300330033003300,0xcccc0000cccc0000,0x3333000033330000]]
def s21_P_4 : List (List Nat) := [[60,82]]
def s21_d_4 : List (List Nat) := decS s21_W 6 [0x6303959561929305,0x8517204951740a95,317113429467209]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_4 2 [16]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 6 = s21_d_4.length := by decide +kernel
def s21_P_5 : List (List Nat) := [[60,33,73,74,61,63,62,66,83,84,69,85,86,87,70,75],[88,65,67,35,71,72,76,77,78,79,58,80,81]]
def s21_d_5 : List (List Nat) := decS s21_W 32 [0x1293406191292306,0x1234061293407966,0x123406123401a60a,0x405961230395962a,0x2340619172406613,0xa96192340096619,0x39613a234061234,0x2406623403961724,0x2408617240096617,0x9234061240098661,0x1234a061c923051c,0x1230496123404966,0x1235a40612304956,0x612893061236a406,0x1237a06128930096,0x230b961299306966,97]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 6) (nx := s21_x_4) (decH s21_P_5 105 [0x9028901525086480,0x5291508294017090,0x9174390170091731,0x595119641a949019,0xb964590461964196,0x32320232303213c9,0xd901691501549392,0x791a0af9301e9169,126892586]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 32 = s21_d_5.length := by decide +kernel
def s21_P_6 : List (List Nat) := [[60,33,46,61,62,45,21,63,6,78,66,38,43,27,39,41],[79,25,86,30,98,99,100,101,36,104,40,26,83,84,85,29],[89,90,31,91,92,93,96,97,68,35,44,110,111,51,113,87],[88,28,94,95,32,34,37,102,103,105,106,107,108,42,109,75],[47,48,49,50,52,53,54,55,56,57,58,112,59,64,114]]
def s21_d_6 : List (List Nat) := decS s21_W 35 [0x1234059612923406,0x1234039619123406,0x3406124085172405,0x40796612340612d9,0x2530612340096123,0x8930517250e968a1,0x5300976172530712,0x25306125309a6172,0x53087f9125086aa1,0xba05125300987612,0x25306ca125306123,0x530fa612ea3051da,0x231b0510b2530612,0x13b250512b253061,0x712305b512504b5,0x612530697612536b,83759719397298950]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 32) (nx := s21_x_5) (decH s21_P_6 454 [0x3a30892a892a890,0xa6b9945a4a049049,0x8b3047b301303736,0xaa9038a037a0306a,0xba0aa43a0a99aa99,0xb404147409b993ca,0xeada047a04bb403a,0x3049011911911914,0x1c9b93daaa01cb1,0x94e9d930fa0bfa01,0xbeb3db43f913f94f,0x943430301313030f,0x9592959295929592,0xc990a0eaba8a4a62,0x4343101d9b92c1c0,0x1a63031303c36913,0x35a4c1a693691a69,0x4394640105c41474,0x3e9c94ca1b439439,0x2620201212727204,0x3016c10501212120,0x2b10b91190953b2b,72366634154084614,0x1721251b3b2c9395,0x1272720217c12060,0x2520952020202012,0x395209c010d918c1,0x801ac18e9010b52,0xb502620121721212,0x1cc15bc05054b54,0x7121202121260172,0x5ec1501dc1020272,0x585185185606051,0xa00dfc505805058,0xd020d650910d0216,0x92097940d5b2130,0x90265b2050d0a792,34050199]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 35 = s21_d_6.length := by decide +kernel
def s21_P_7 : List (List Nat) := [[33,45,60,6,20,46,21,3,63,27,8,15,19,23,22,42],[24,44,87,88,89,90,91,92,5,4,7,94,96,97,9,100],[101,102,34,11,12,14,16,17,18,37,83,84,85,86,93,95],[98,99,103,104,10,105,13,106,107,108,109,110,111,112,113,114],[115,116,117]]
def s21_d_7 : List (List Nat) := decS s21_W 13 [0x612537b06123405,0x8b6125308617253,0x530612539b061253,0xab612530e96f912,0x530612d953061253,0x3009612530796612,293]
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 35) (nx := s21_x_6) (decH s21_P_7 274 [0xb3b2b1b267878787,0xc9b902020a929904,0x32f90a320af9e9d9,0x901a401a0523215b,0x2096b0092a032990,0x25a197b0104a3a3,0x23a92195a19218b2,0x209a080408a7a36a,0x159a030bb01ab09b,0x21203cb21aa12aa4,0xdb016a040ba0ba01,0xca292fb035606eb0,0x12a229ca292030c2,0x2c01c20ea040da52,0xfa41fa1ea10da013,0x14c323c101b90b13,0x394394131315c30b,0xc1517a3a5c964394,0x139c8c607c250526,0x9636923035949313,0x1513d96949593594,0x6189210141791369,0x8a4a5e9891791791,1251473]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 13 = s21_d_7.length := by decide +kernel
def s21_P_8 : List (List Nat) := [[1,0,2,83,84,85,86,87,88,89,90,91,92,93,94,95]]
def s21_d_8 : List (List Nat) := decS s21_W 1 [1200901]
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 13) (nx := s21_x_7) (decH s21_P_8 19 [0x1909876543201010,452469537065]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 1932320149290941168
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,20,22,23,25,27,28],[0,1,2,3,8,10,16,17,18,19,21,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,1048576,4194304,8388608,33554432,134217728,268435456]
def s22_QM : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,2097152,16777216,67108864,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s22_P_7 : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := decS s22_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_7 1 [0]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 12154297287713799420
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15,18,19,21,23,27,29,31],[0,1,8,9,14,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,256,512,16384,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P_7 : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := decS s23_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_7 1 [0]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 4485090715960753726
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (85,3,[1,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(85,3,[1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32]
def s24_QM : List Nat := [1,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 7 5 3 8 4681 32767 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s24_P_3 : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := decS s24_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_3 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 574780672900204538
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17476,3,[2,3],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s25_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_5 : List (List Nat) := [[2,1,0]]
def s25_d_5 : List (List Nat) := decS s25_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_5 6 [1056784]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 465566715463730806
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (15,3,[0,1],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(15,3,[0,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,32,64,512,1024]
def s26_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s26_P_4 : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := decS s26_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 1 = s26_d_4.length := by decide +kernel
def s26_P_5 : List (List Nat) := [[0,3,1,2]]
def s26_d_5 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 1) (nx := s26_x_4) (decH s26_P_5 4 [12816]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 465835563236653818
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,20,28),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3435973836,6,[2,3,0,4],false) := mkSlice (w := 2) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1431655765,5,[1,2,4,3],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(3435973836,6,[2,3,0,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,1,2,4],false),(1431655765,5,[1,2,4,3],false),(983055,4,[0,1,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(1,0,2)]),(3,[]),(1,[(1,0,2)]),(0,[(0,0,1)]),(1,[(0,2,3)]),(0,[(0,0,1),(1,0,2)]),(2,[(1,0,2)]),(3,[(0,1,3)]),(4,[]),(1,[(0,2,3),(1,0,2)]),(3,[(2,1,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,8,10,16,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s27_QM : List Nat := [1,4,256,1024,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 14 14 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xf000f000f000f000,0xfafafafafafafafa,0xff00ff00ff00ff00]]
def s27_P_5 : List (List Nat) := [[11,12,10,8,13]]
def s27_d_5 : List (List Nat) := decS s27_W 1 [2441477]
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_5 9 [5369761842]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := by decide +kernel
def s27_P_6 : List (List Nat) := [[11,5,7,3,10,14,9,6]]
def s27_d_6 : List (List Nat) := decS s27_W 2 [620194659905798]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 1) (nx := s27_x_5) (decH s27_P_6 22 [0x716015041310403,2105381]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 2 = s27_d_6.length := by decide +kernel
def s27_P_7 : List (List Nat) := [[11,2,0,14,4,9,1,15]]
def s27_d_7 : List (List Nat) := decS s27_W 1 [2502917]
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 2) (nx := s27_x_6) (decH s27_P_7 13 [411294931895042]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 12144234299596012736
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(21845,4,[1,2,3],false),(13369548,3,[0,2,4],false),(202116108,3,[0,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[6,7,10,11,12,13,14,15,19,23,27,29,31],[0,1,2,3,4,5,8,9,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,1024,2048,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,4,8,16,32,256,512,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfff0fff0fff0fff0]]
def s28_P_5 : List (List Nat) := [[1]]
def s28_d_5 : List (List Nat) := decS s28_W 1 [72556806]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_5 1 [0]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := by decide +kernel
def s28_P_6 : List (List Nat) := [[2,0,1,3]]
def s28_d_6 : List (List Nat) := decS s28_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 1) (nx := s28_x_5) (decH s28_P_6 8 [36766224]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1935134942008376058
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,22,30),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s12_B s12_L (by decide +kernel)
def s29_Z : List SliceD := [(4294901760,6,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,22,23,25,27,28],[0,2,8,10,16,18,21,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,4194304,8388608,33554432,134217728,268435456]
def s29_QM : List Nat := [1,4,256,1024,65536,262144,2097152,16777216,67108864,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P_6 : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := decS s29_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_6 1 [0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 12158778622231750844
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s30_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P_4 : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_4 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 1943895850660535034
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s31_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P_4 : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := decS s31_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s31_P_4 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 16927037485566454504
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (255,4,[0,1,2],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
def s32_Z : List SliceD := [(255,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s32_QM : List Nat := [1,2,4,16,256,1024,4096]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_4 : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := decS s32_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s32_P_4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 12948046500200494
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32]
def s33_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 4095 4 12 4096 68736258049 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_3 : List (List Nat) := []
def s33_d_3 : List (List Nat) := decS s33_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s33_P_3 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def stop_T : Nat := 230562969837682636
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18),(5,13,45)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,3,2,1,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,3,5,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[0,3,1,2,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,4,3,2,5],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[5,2,1,4,0],true) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,7,[1,0,3,5,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1431655765,7,[3,1,2,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914689804861440,7,[3,2,1,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,7,[0,1,4,3],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3472328296227680304,7,[4,0,3,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297641735351828480,6,[3,2,1,5],false) := mkSlice (w := 17) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,4,3,5],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,6,[1,0,3,5],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12297829379609722880,6,[1,4,3,2],false) := mkSlice (w := 33) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (67555025218437360,6,[0,5,1,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4222189076152335,6,[0,5,1,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,5,[1,0,3,2],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374966855136706560,5,[2,1,4,0],true) := mkSlice (w := 40) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,0,3,2],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,3,2,1],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5787213825698693120,6,[1,3,4],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (361700864106168320,4,[3,1,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],true) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (21845,4,[1,3,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1157442765409226768,4,[5,3,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (263882790727680,3,[5,1,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3458817291183992832,3,[5,4,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (22518341734236160,3,[1,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2814792716779520,3,[1,4],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2814749767761920,3,[1,5],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2314850209007403008,3,[3,5],false) := mkSlice (w := 21) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[0,1,4,3,5],false),(6148914691236517205,9,[5,3,2,1,4],false),(3689348814741910323,8,[4,0,3,5,2],false),(4294967295,8,[0,3,1,2,4],false),(12297829382473034410,8,[1,4,3,2,5],false),(18374966859414961920,7,[5,2,1,4,0],true),(281470681808895,7,[1,0,3,5,2],false),(1431655765,7,[3,1,2,4],false),(6148914689804861440,7,[3,2,1,4],false),(17361641477096079360,7,[0,1,4,3],false),(3472328296227680304,7,[4,0,3,5],false),(12297641735351828480,6,[3,2,1,5],false),(11574427654092267680,6,[1,4,3,5],false),(264913582878960,6,[1,0,3,5],false),(12297829379609722880,6,[1,4,3,2],false),(67555025218437360,6,[0,5,1,4],false),(4222189076152335,6,[0,5,1,4],false),(4042322160,5,[0,1,3,4],false),(281470681743360,5,[1,0,3,2],false),(18374966855136706560,5,[2,1,4,0],true),(3689348813882916864,5,[4,0,3,2],false),(6148820867675914240,4,[5,3,2,1],false),(5787213825698693120,6,[1,3,4],false),(361700864106168320,4,[3,1,4],false),(1426085120,4,[1,2,4],true),(21845,4,[1,3,2],false),(1157442765409226768,4,[5,3,4],false),(263882790727680,3,[5,1,0],true),(252641280,3,[0,3,1],false),(3458817291183992832,3,[5,4,0],true),(22518341734236160,3,[1,4],false),(2814792716779520,3,[1,4],false),(2814749767761920,3,[1,5],false),(2314850209007403008,3,[3,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(3,0,4)]),(1,[(0,3,4)]),(0,[(3,1,2)]),(0,[(3,1,4)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(1,[(2,1,3)]),(1,[(3,3,4)]),(8,[(3,2,3)]),(1,[(0,1,3)]),(4,[]),(7,[(0,0,1)]),(8,[(3,0,2)]),(0,[(1,0,1),(3,2,5)]),(1,[(2,3,4)]),(8,[(2,2,3)]),(7,[(2,1,3)]),(1,[(0,1,2)]),(7,[(0,0,2)]),(1,[(0,1,4)]),(1,[(3,1,4)]),(8,[(3,0,3)]),(8,[(1,2,3)]),(7,[(1,1,3)]),(0,[(1,0,3),(3,1,5)]),(0,[(2,0,3)]),(1,[(2,1,4)]),(7,[(2,0,3)]),(0,[(1,0,3),(3,2,5)]),(0,[(3,0,3),(1,1,5)]),(8,[(1,0,3)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(2,4,5)]),(1,[(3,1,3)]),(0,[(1,0,2),(3,1,5)]),(0,[(1,0,2),(0,4,5)]),(0,[(3,0,2),(1,1,5)]),(18,[]),(0,[(3,1,3)]),(0,[(0,1,3),(0,2,4)]),(1,[(1,3,4)]),(5,[(1,2,3)]),(0,[(0,2,3),(1,1,5)]),(0,[(3,2,3),(1,1,5)]),(0,[(1,1,3)]),(1,[(1,1,3),(0,2,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(1,1,3),(0,2,4)]),(0,[(3,1,3),(1,2,5)]),(0,[(3,1,3),(0,2,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(1,1,2),(1,3,4)]),(0,[(3,3,4),(1,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2),(2,3,4)]),(0,[(3,1,2),(3,3,4)]),(7,[]),(0,[(3,1,4),(0,2,3)]),(0,[(3,1,4),(1,2,3)]),(0,[(3,2,3),(3,1,4)]),(0,[(3,1,4),(2,2,3)]),(0,[(0,0,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(1,2,3),(0,0,5)]),(8,[]),(0,[(1,2,3),(3,0,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(2,2,3),(2,4,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,2,5)]),(9,[]),(0,[(3,3,4),(1,0,5)]),(0,[(3,3,4),(1,1,5)]),(0,[(3,3,4),(1,2,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(3,2,4),(1,1,5)]),(0,[(3,2,4),(1,3,5)]),(1,[(1,1,3)]),(1,[(3,3,4),(1,1,3)]),(0,[(1,0,1),(1,1,3)]),(4,[(1,0,2)]),(16,[]),(10,[]),(1,[(2,1,3),(0,1,2)]),(1,[(3,3,4),(0,1,2)]),(1,[(3,1,3),(2,2,5)]),(5,[]),(8,[(0,2,3),(0,0,1)]),(1,[(2,3,4),(0,1,2)]),(1,[(0,1,2),(1,3,5)]),(1,[(0,1,2),(2,3,5)]),(7,[(0,0,2),(2,1,4)]),(1,[(0,1,4),(1,3,5)]),(1,[(3,1,4),(2,2,5)]),(4,[(0,2,3)]),(12,[]),(0,[(2,0,3),(3,1,2)]),(8,[(3,2,3),(0,0,1)]),(0,[(1,1,3),(1,0,3)]),(1,[(1,1,4),(3,3,5)]),(1,[(0,3,4),(0,1,2)]),(0,[(1,1,3),(1,0,2)]),(25,[]),(1,[(2,1,3),(3,3,4)]),(7,[(0,0,2),(1,3,4)]),(1,[(0,1,2),(2,4,5)]),(1,[(1,3,4),(1,1,3)]),(21,[]),(8,[(1,2,3),(0,0,1)]),(7,[(1,1,3),(0,0,2)]),(1,[(2,1,4),(1,3,5)]),(7,[(2,0,3),(1,1,4)]),(1,[(2,1,4),(1,1,3)]),(1,[(1,1,3),(3,4,5)]),(0,[(1,1,3),(3,0,2),(2,5,6)]),(0,[(3,0,2),(1,1,3)]),(1,[(0,1,3),(1,4,5)]),(2,[(0,0,3)]),(0,[(0,1,3),(0,2,4),(1,5,6)]),(0,[(1,1,3),(0,0,5)]),(0,[(3,2,3),(1,1,3),(0,0,6)]),(0,[(1,1,3),(0,0,5),(0,2,5)]),(0,[(1,1,3),(3,0,5)]),(10,[(3,1,2)]),(14,[(1,0,1)]),(14,[(3,0,1)]),(2,[(3,1,2),(0,2,3)]),(1,[(2,1,3),(1,4,5)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,1,3),(1,2,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,3),(2,2,5)]),(23,[]),(14,[]),(0,[(3,1,4),(1,2,5)]),(20,[]),(0,[(1,1,3),(1,2,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(3,2,3),(1,1,3)]),(10,[(2,0,2)]),(0,[(1,1,3),(0,4,5)]),(0,[(2,1,3),(0,2,4)]),(0,[(3,2,4),(1,1,3)]),(0,[(3,2,3),(1,1,3),(0,4,6)]),(0,[(1,1,3),(3,4,5),(3,2,5)]),(0,[(1,1,3),(0,2,4),(1,0,6)]),(0,[(1,1,3),(0,2,4),(1,1,6)]),(0,[(1,1,3),(0,2,4),(2,5,6)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,1,3),(1,2,3)]),(1,[(2,1,3),(1,1,4)]),(0,[(3,1,3),(3,1,4),(2,2,6)]),(0,[(3,1,3),(0,2,4),(1,5,6)]),(0,[(3,1,3),(0,2,4),(1,1,6)]),(0,[(3,1,3),(0,2,4),(1,3,6)]),(1,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(2,1,5)]),(0,[(3,1,2),(1,2,3)]),(0,[(1,2,3),(0,4,5)]),(0,[(0,1,2),(1,3,4),(3,5,6)]),(8,[(0,2,3)]),(3,[(1,2,4),(0,1,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(1,1,2),(1,3,4),(3,1,6)]),(0,[(1,1,2),(1,3,4),(0,5,6)]),(0,[(2,1,2),(1,3,4),(3,5,6)]),(0,[(3,1,2),(0,0,3)]),(0,[(3,1,2),(1,3,4),(3,1,6)]),(11,[]),(1,[(1,1,4),(0,2,5)]),(1,[(1,0,3),(3,1,4),(1,3,6)]),(0,[(3,1,4),(0,2,3),(1,5,6)]),(6,[(3,1,2)]),(0,[(3,2,3),(3,1,4),(1,5,6)]),(13,[(3,0,3)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(3,3,4),(1,1,3)]),(0,[(1,1,3),(2,4,5)]),(0,[(3,1,4),(1,3,5)]),(8,[(0,0,1)]),(0,[(3,3,4),(1,2,3)]),(0,[(2,2,3),(3,3,4)]),(0,[(2,2,3),(1,3,4)]),(0,[(0,3,4),(0,2,4)]),(0,[(0,2,3),(1,1,5),(0,4,6)]),(0,[(0,2,3),(1,1,5),(2,4,6)]),(1,[(1,1,4)]),(1,[(3,1,4),(1,3,5)]),(0,[(1,3,4),(3,1,5),(0,2,6)]),(0,[(1,3,4),(3,1,5),(3,2,6)]),(0,[(0,2,4),(1,1,5),(1,3,6)]),(7,[(2,0,1)]),(0,[(0,2,4),(1,3,5),(3,1,6)]),(15,[]),(1,[(0,1,2),(1,1,3)]),(1,[(3,3,4),(0,1,2),(1,1,3)]),(24,[]),(1,[(3,3,4),(1,1,3),(0,2,6)]),(1,[(0,1,2),(1,1,3),(1,4,5)]),(1,[(0,1,2),(2,4,5),(1,1,3)]),(19,[]),(0,[(1,1,3),(1,0,2),(0,4,6)]),(1,[(2,1,3),(3,3,4),(0,1,2)]),(25,[(0,1,2)]),(1,[(3,3,4),(0,1,2),(1,4,6)]),(1,[(0,1,2),(1,3,5),(1,4,5)]),(0,[(1,1,3),(1,0,2),(0,5,6)]),(1,[(1,3,4),(0,1,2)]),(1,[(1,3,4),(0,1,2),(1,1,3)]),(1,[(1,3,4),(1,1,3),(0,2,6)]),(1,[(1,3,4),(0,1,2),(1,3,6)]),(1,[(0,1,2),(1,3,4),(1,5,6)]),(10,[(0,1,2)]),(2,[(0,1,2),(0,0,2)]),(1,[(3,3,4),(1,1,3),(3,4,6)]),(0,[(1,1,3),(3,0,5),(1,4,6)]),(9,[(2,1,3)]),(0,[(1,1,3),(3,0,5),(2,4,6)]),(33,[]),(0,[(1,1,3),(1,1,2),(1,2,3)]),(2,[(0,0,2),(0,0,3)]),(2,[(0,0,3),(2,2,5)]),(0,[(1,1,3),(1,2,3),(3,1,6)]),(10,[(0,2,3)]),(10,[(0,0,2)]),(28,[]),(0,[(1,1,3),(1,2,3),(3,0,6)]),(6,[(3,0,2)]),(7,[(2,0,1),(0,0,2),(1,1,5)]),(32,[]),(0,[(0,2,4),(1,3,5)]),(1,[(2,1,3),(1,1,4),(0,2,6)]),(18,[(0,2,3)]),(10,[(3,2,3)]),(17,[]),(2,[(0,0,2),(2,3,5)]),(2,[(3,2,3),(2,0,5)]),(1,[(0,1,2),(1,3,4),(3,5,6)]),(0,[(1,1,3),(0,2,5),(1,1,2)]),(1,[(2,3,4),(0,1,2),(1,3,6)]),(1,[(0,1,2),(3,3,4),(1,5,6)]),(9,[(1,2,3)]),(1,[(0,1,2),(1,4,5),(3,3,6)]),(2,[(0,2,4),(0,1,5),(0,0,5)]),(0,[(1,1,3),(3,0,5),(0,4,5)]),(0,[(3,2,4),(1,1,3),(0,2,6)]),(7,[(0,0,2),(1,1,4)]),(0,[(1,1,3),(3,2,4),(2,5,6)]),(13,[]),(1,[(0,1,2),(1,4,5)]),(0,[(0,2,4),(1,1,5),(2,3,6)]),(0,[(0,2,4),(1,1,5),(0,3,6)]),(0,[(0,2,4),(1,1,5),(3,3,6)]),(1,[(0,1,2),(0,0,4),(1,5,6),(3,3,7)]),(7,[(2,0,1),(0,0,2)]),(6,[(0,0,2)]),(3,[(2,1,2),(0,1,2)]),(0,[(0,2,4),(1,1,5),(0,3,6),(1,3,6)]),(1,[(1,3,4),(0,1,2),(1,3,6),(1,4,6)]),(4,[(1,0,2),(0,2,3)]),(1,[(1,1,3),(0,1,2),(1,4,6),(3,3,7)]),(2,[(0,2,4),(0,0,3),(2,2,6)]),(27,[]),(10,[(2,2,3)]),(9,[(2,1,2),(3,3,4)]),(6,[(0,2,4),(3,0,2)]),(20,[(0,2,3)]),(29,[]),(1,[(0,3,4),(0,1,2),(1,5,6)]),(2,[(0,2,4),(3,1,5),(0,3,5)]),(30,[]),(22,[(1,0,1)]),(31,[]),(2,[(0,2,4),(0,0,3)]),(1,[(0,1,2),(2,3,5),(0,0,4),(1,1,7),(3,3,8)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(1,1,5),(2,3,6),(3,3,6)]),(22,[(0,0,2),(1,1,3)]),(26,[]),(9,[(0,0,3),(1,1,2),(0,1,2),(1,3,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,15,19,23,24,25,27,29,31,34,35,38,39,40,41,42,43,44,48,49,52,53,56,57],[0,1,4,5,14,16,17,18,20,21,22,26,28,30,32,33,36,37,45,46,47,50,51,54,55,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,32768,524288,8388608,16777216,33554432,134217728,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,2,16,32,16384,65536,131072,262144,1048576,2097152,4194304,67108864,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 298 298 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf000f000f000f000,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0x3333000033330000,0x3300330033003300,0xfcccfcccfcccfccc,0xffffccccffffcccc,0xfffff000fffff000,0xf0c0f0c0f0c0f0c0,0x3333333300000000,0xcccc0000cccc0000],[0xfcccf000fcccf000,0xff000000ff00,0xffccccccffcccccc,0xffffff00ffffff00,0xffffcccccccccccc,0xffff000000000000,0xffcc0000ffcc0000,0xfffff00000000000,0xffffffffcccccccc,0x5544554455445544,0xff000000ff000000,0x3333300033333000,0xfff00000fff0000,0xccc0ccc0ccc0ccc,0xff000000ff0000,0x5555500055555000],[0xffccff00ffccff00,0xffffaaaaffffaaaa,0xffcc0000ffcc,4294901760,0xffffff0000000000,0xffffffffff00ff00,0xf0f0f000f0f0f000,0xaa88aa88aa88aa88,0x5555550055555500,0xffff00000000,0xff00ff00000000,0xcccc0000cccc,4294963200,4294967040,0x3333330033333300,0xffffffffffff0000],[0xcc00cc00cc00cc,0xffccffcc00000000,0x5444544454445444,0xccccffccccccffcc,0xf000f0f0f000f0f0,0xeeeeeeeeeeeeeeee,0xf0000000f000,0x3333333333003300,0xff00ff0000000000,4278255360,0xff00cc00ff00cc00,0xcc00cc00cc00cc00,0xffffaaaa00000000,4294945450,0xffffffffaaaaaaaa,0x5555555500000000],[0xfcccccccfccccccc,0xfccc0000fccc0000,0x3300ff003300ff00,0xffff3300ffff3300,4291624908,0x5444500054445000,0xddddccccddddcccc,0x3000300030003000,0xffffff00ff00ff00,0x5555000055550000,0xccccc000ccccc000,0xccccccccffffcccc,0xa888a888a888a888,0xcccccccc00000000,0xaaffaaffaaaaaaaa,0xffff0000cccc0000],[0xffaaffaaffaaffaa,0x3030f0f03030f0f0,0xfff0fff00000000,0xfffffffff000f000,0x3333222233332222,0xfcccfccc00000000,0x5500550055005500,0xcccc0000ffff0000,0xffffffff55005500,0xaaffaaff00000000,56075948667648,0xf030f030f030f030,0xccff0000ccff0000,0xffffaaaaaaaaaaaa,0xf000f000f0f0f0f0,0xf333f000f333f000],[0xfccc0000fccc,0xffff0000ff000000,0xf0000000f0000000,0xfaaafaaafaaafaaa,0x3333330033003300,0xccffccccccffcccc,3435973836,0xffffffff54445000,0xaaaaa000aaaaa000,4241292492,0xffccffccff00ff00,0xfffffccccccccccc,0xffffcccc00000000,0xffffffff33003300,0xff00cc00ff00cc,0xffccffcccccccccc],[0xf0c0f000f0c0f000,0xafffafffaaaaaaaa,0xff00cc00cc00cc00,0xf000f00000000000,4026593280,0xffff0000cccc,0x3333333333330000,0xccccffffcccccccc,0xccffccffcccccccc,0xfccffccffcc,0xffccaa88ffccaa88,0xfffff000ccccc000,0xffffccccffcccccc,0xffff330033003300,0xffffffccffccffcc,0xcc00ff00cc00ff00],[0xffcc00ccffcc00cc,0xffffffff55445544,0xaabbaabb00000000,0x5000500050005000,0x3333333330003000,0x333000003330000,0xffff0000ffff00,0xcccccc00cccccc00,0xfcccf00000000000,0xee00ee00ee00ee00,0xffcc0fccffcc0fcc,0xffccffccffcc,0xffffccccfccccccc,0xf333f333f000f000,0xfffff000f000f000,0xf000f030f000f030],[0x33330000333300,56075093029632,0xeeee0000eeee,0xffff3333ffff0000,0xccffccff00000000,0xaaaaaa00aaaaaa00,0xfffffcccfffffccc,0x4444444444444444,0xffffffff50005000,0xafffafff00000000,0xffff0000ff00,0xccccf000ccccf000,0xffffc000ffffc000,0xffffffff44444444,0xbbbbbbbb00000000,0xaa88ffccaa88ffcc],[0xffffcc00ffffcc00,0xfff0ccc0fff0ccc,4294954188,0xfff0fff0ccc0ccc,0xfcccfccccccccccc,0xffff0000f0000000,0xff003300ff003300,0xccccccccffccffcc,0xeeeeeeeeaaaaaaaa,0xffcccccc00000000,0xff00ff00ffccffcc,0xf0f0f0f0f000f000,0xabbbafff00000000,0xfccca888fccca888,0xfccffcc0fccffcc,0xffff5000ffff5000],[0xffffffff0000,0xffff0000f000,0xdcccdcccdcccdccc,0xf000c000c000c000,0xfffffcccfcccfccc,0xfff0ccc0ccc0ccc,0xff33cc33cc33cc,0xeeee0000eeee0000,0xfffff0c0fffff0c0,0xf3f00000f3f0000,0xccccccccfcccfccc,0xcfffcfffcccccccc,0x333033300000000,0xff00cc00cc00cc,0x5544550055445500,4291611852],[0x33333300000000,0xffff00ff00000000,0xff33ff00ff33ff00,0xff00ff00cc00cc,0xff33ff33ff00ff00,0xff00ff00ffffff00,0xfcccf00054445000,0x3333100033331000,0xefccefccefccefcc,0x3330fff00000000,0xffcc1100ffcc1100,0xafccafccafccafcc,0xfccccccc00000000,0x333333300000000,0xf000f030f030f030,0xa888a000a888a000],[4241289216,0xfccc0cccfccc0ccc,0xffffffff54445444,52777363451904,0xeee0eee0eee0eee,0xfff0aaa0fff0aaa,0xf555f000f555f000,0x33cc33cc33cc33cc,0xffff3000ffff3000,0xccccfcccccccfccc,0xcfffcccccfffcccc,0xfffff000ffff0000,0xffff0000fffff000,0xfff0fff0fff0000,0xf000f000fffff000,0xff330000ff330000],[0xffff000033000000,0x3333cccc3333cccc,0xff00ffff00ff00,0xffffccccff00cc00,0xffffcccc0000cccc,0xffffffccff00ff00,0x33330000ffff0000,0xfcccfcccf000f000,0xffff000033330000,0x3333ff330000ff00,0xc000c000c000c000,0xff44ff44ff44ff44,0x33333300003300,0xffffffffffcccccc,0xee00ee00ee00ee,0xf0a0f0a0f0a0f0a0],[0xccffcc00ccffcc00,0xff00ff00cc00cc00,0xcc00cc00ff00ff00,0xffffffff0000ff00,0xff00ff00ff00,0x33003300ff00ff00,0xff00ff0033003300,0xff000000ffff0000,0xffffff00000000,0xffffccccdccccccc,0xffff000054440000,0xffffccccf000c000,56079384641484,0xffff0000ffff000,0x3333300000000000,858992640],[0xffccffcc0fcc0fcc,0xfcccccccffffcccc,0xffff3300ff003300,0xffff3300ffcc3300,0xfcccfcccfccc,0xfffffccc00000000,0xffff0000fccc0000,0x3333003333000000,0x333333ffcccccc,0xf010f010f010f010,0xccccffeeccccffee,0x3333110033331100,0xff33aa22ff33aa22,0xffddffccffddffcc,0xfdddfcccfdddfccc,0x55dd00cc55dd00cc],[0xffffcc00cc00cc00,0xffff00ffcccc00cc,0x3222322232223222,0xfaaa0000faaa0000,0xfaaa0000faaa,0xafff0000afff0000,0xcfff0000cfff0000,0xfff0000ffff0000,0xffff00000fff0000,0xffff0fffffff0000,0xf0000000ffff0000,0xffeeaaaaffeeaaaa,0xf000fffff000f000,0x5555504055555040,0xeeffeeffaaaaaaaa,0xffffff00cccccc00],[0xffffff000000ff00,0xffffffff55445500,0xaabbaaff00000000,0x3333ff003333ff00,0xccccff00ccccff00,0x3333ffff3300ff00,0x3333ffff33330000,0xccccffffcccc0000,0xff33cc00ff00cc00,0xccccffffcccc,0xffcc0000cccc0000,0x3300330033333300,0xffff3333ff003300,0xbbbbaaaa00000000,3149638314,0xf000f000f030f030],[0xf030f030f000f000,0xccccffffcc00ff00,0xffcc0000cccc,0xffccccccff000000,0xccccffcc0000ff00,0xf000f000fcccfccc,0xff333333ff000000,0xabbbabbb00000000,0xfffffffffcccfccc,0xfcccfcccfccc0000,0xfccc0000fcccfccc,0xf3330000f3330000,0x3333330033330000,0x3333000033000000,56294136361728,0xccccffffccccffcc],[0x3333000033333300,0x3333003333330000,0xffccccccffffcccc,0xccccffccffccffcc,0x3333333300003300,0xaaffaaaa00000000,2868882090,0x33000000330000,0xbb00bb00bb00bb00,0xffff4444ffff4444,0xbbbb0000bbbb0000,0x3322332233223322,0xffaa0000ffaa0000,0xffaa0000ffaa,0xddccddccddccddcc,0xffff5500ffff5500],[0xaaff0000aaff0000,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0x33ff000033ff0000,0xfaeafaeafaeafaea,0xff00ff000000ff00,0xffff00ccffff00cc,0xbbaabbaabbaabbaa,0x3000f0003000f000,0xff00cc00ffffcccc,0xff00ffccff00ffcc,0xbbbbaaaabbbbaaaa,0xf030f000f030f000,0xffffffff33330000,0xccccffff00000000,0xffffccccffff0000],[0xffff0000ffffcccc,0x3fff00003fff0000,0xffffff00ffff0000,0xff0000ffff0000,0xffff0000ffffff00,0xffff000000ff0000,0xffff00ffffff0000,0xffaaaaaaffaaaaaa,0xffffffffff000000,0xcccccc00cccccc,0xcccc00cccccc00cc,0xaaffaaaaaaffaaaa,0xcc00cccccc00cccc,0xffffffff00ff0000,0xff00ffff00000000,0xff00ff00ff000000],[0xff000000ff00ff00,0xccc3fcc3fcc3fcc,0xfff3ccc3ccc3ccc,0xfff3fcc3fcc3fcc,0x5577500055775000,0x5577504055775040,0xffcc5000ffcc5000,0x33f03300000000,0xffff3300f3003300,0xab00af00ab00af00,0x5555555554445000,0xabbbafffaaaaaaaa,0xdddddccc55555000,0x3fff3f003f003f00,0x5777544457775444,0xffff544454445444],[0x333fccc0333fccc,0x3330333fcccfccc,0xcfffcf00cf00cf00,56075143361280,0x5555544454445444,0xf333f222f333f222,0x333022203330222,0xf333a222f333a222,0xf0d0f0c0f0d0f0c0,0xddd0ccc0ddd0ccc,0xa888fccca888fccc,0x5ddd0ccc5ddd0ccc,0xffffcc00ff00cc00,0x33cc000033cc0000,0xcc330000cc330000,0xffff554455445544],[0xfcc0fccffccffcc,0xfffff0c000000000,4294963392,0xffff0000f0c00000,0xafbfafbfaaaaaaaa,0xfffff0c0f0c0f0c0,0x33ff3300000000,0xffcc3300ffff3300,0xccffcc00cc00cc00,0xfaeafaaafaeafaaa,0x5040500050405000,0xeeffaaffaaaaaaaa,0x3300cc003300cc,0xdccc5000dccc5000,0xfeeefaaafeeefaaa,0xfffffffffcccf000],[0x3333f0003333f000,0xfcccf000cccc0000,0x3333ffff3000f000,0xcccc0000fcccf000,0xfcccf000fcfcf0f0,0xff33ff00cc00cc,0xff00cc00ff33cc00,0xffffffccff00ffcc,0xfccc3000fccc3000,0xffff3333f0003000,0xf333f00000000000,4080267264,0x7333500073335000,0xf333f00033330000,0xccccffffc000f000,0x33330000f333f000],[0xf333f000fffff000,0xfcccccccf0000000,0x33333000fffff000,0xccccfccc0000f000,0xddddddcc55555500,0xfffff000fcccf000,0xfffff000f333f000,0xfffff00033333000,0xfcccf000fffff000,0xf3333333f0000000,0xccccc000fffff000,0x3333f3330000f000,0xccccfeeeccccfeee,0xffffc00000000000,0xffffc000c000c000,0xab00ab00ab00ab00],[0x5555544455555444,4294966476,0xabbbaaaaabbbaaaa,0x5555555554445444,0xffff0000fccc,0xabbbabbbaaaaaaaa,0x333033303330000,0xfcccfcccfffffccc,0xfcccfccc0000fccc,0xfcccfffffcccfccc,0xffff0ccc0ccc0ccc,0xf333f333f3330000,0xccc0cccffff0ccc,0xcccffff0ccc0ccc,0xffff300030003000,0xfffff0000000f000],[0xfccc0000cccc0000,0x333000033330000,0x3333300033330000,0xccccffffccccfccc,0x3333000003330000,0x3333000033333000,0x3333033333330000,0x3333300030003000,0xf333f333f333f000,0xccc0ccc0fff0ccc,0xccc0fff0ccc0ccc,0xffffffff55444444,0xaabbbbbb00000000,0xffeeeeeeaaaaaaaa,0x5555555555444444,0xcccc0000cccc00],[0x3333330000003300,56075952009984,0xffffffccccccffcc,0x5444544454545454,0x5555500055555050,0x3333300033333030,0x5555554455445544,0xf0f0f0c0f0c0f0c0,0xf0c0f0c0f0f0f0c0,0xeeeeee00eeeeee,0xee00eeeeee00eeee,0xf040f040f040f040,0xf444f444f444f444,0xff444444ff444444,0x44ff444444ff4444,0x3322ffaa3322ffaa],[0xcc88ffaacc88ffaa,0xddcc5500ddcc5500,0x7733550077335500,0x33ff22aa33ff22aa,0xccff88aaccff88aa,0xffcceeccffcceecc,0xccffcceeccffccee,0xf000f050f000f050,0x2200330022003300,0x3311330033113300,0xf050f000f050f000,0xeeccffcceeccffcc,0xdd55cc00dd55cc00,0x7755330077553300,0x33ff330033ff3300,0x33ff33ff33003300],[0xccffccffcc00cc00,0x33ff33ff33ff0000,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0xfffffffff0c0f0c0,0xf3f0f3f00000000,0xccffcc00ccffcc,0xcc00ccffccffcc,0xffccffcc00cc00cc,0xf0f0f0c0f0f0f0c0,0xf0c0f0f0f0c0f0f0,0xffccffccffcc0000,0xffccffcc0000ffcc,0xffcc0000ffccffcc,0xffff00cc00cc00cc,0xff33ff33ff330000],[0xcc00ccffff00cc,0xccffff00cc00cc,0x3000f0f03000f0f0,0xccffccffccff0000,0x33003300ffff3300,0x3300ffff33003300,0xaa88aa00aa88aa00,0xffccff0000000000,4291624704,0xbbaaffaabbaaffaa,0xffffffff3300ff00,0xccff00ff00000000,0xffccff00cccc0000,0xcccc0000ffccff00,0xccff00ffcccc0000,0xffcccc00ffcccc],[0xff00ccccff00cccc,0xff00ccffffcccc,0xffffcccc00ff00cc,0xff00ff00ffffffcc,0xf000f0c0f000f0c0,0xf000fcccf000fccc,0xff00ffcc0000cccc,0xccccff00ffcc,0xffccff0000cccc,0xc000f000c000f000,0xff33ff0033330000,0x33330000ff33ff00,0x33ff00ff33330000,0xf0c0f0c0f000f000,0x33333300ffffff00,0xccffcccc00ff0000],[0xffffff00cccccc,0xff00ffffcc00cccc,0xf000f000f0c0f0c0,0xff000000ffcccccc,0xffffff0033333300,0xff00ccccffcc,0xff0000ccffcccc,0xcccccc00ffffff00,0x33ff333300ff0000,0xfeeefeeefeeefeee,0xffff0cccffff0ccc,0xccccccc0ccccccc,0xffeeeeeeffeeeeee,0x5544444455444444,0xffffff0000ff00,0xffff00ffff000000],[0xffffff00ff0000,0xff00ffffff000000,0x3333330000000000,858993408,0xfcfcfcccfcfcfccc,0xc0c0ccc0c0c0ccc,0xfffffffff0f0f000,0xf0f0fff00000000,0xff0000ffffff00,0xffffff0000ff0000,0xff00ffffff00,0xffffffffccccffcc,0x3333003300000000,0xccffcccc00000000,3439316172,0xccffccccffffcccc],[0xffffccccccffcccc,0xccff0000cccc0000,0xccff0000cccc,0xfcccfcccfcfcfcfc,0xccc0ccc0c0c0c0c,0xfffff000fffff0f0,0xfff00000f0f0000,0xf0f0f000f000f000,0xffccffccffcccccc,0xccffccffccffcccc,0xf000f000f000f0f0,0xffccffccffffffcc,0x3300330000003300,0xf000f000f0f0f000,0xffccffccccccffcc,0x3300333333003300],[0xf000f0f0f000f000,0xffccccccffccffcc,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xffffffccffffffcc,0x3300000033000000,0xff00ff00ff0000,0xff00ffffff00ff00]]
def stop_P_3 : List (List Nat) := [[297]]
def stop_d_3 : List (List Nat) := decS stop_W 1 [50815556804]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_3 1 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[298,295,297]]
def stop_d_4 : List (List Nat) := decS stop_W 2 [0x79cc51bd4d7d0cc5,236784596]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decH stop_P_4 4 [513]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[295,296,221,298,247,299]]
def stop_d_5 : List (List Nat) := decS stop_W 16 [0x6a03d627d953e7d6,0x6e91506a03d62150,0xa03d6e91510d303d,0xe91532a03d621532,0xf7dcc52532a9abc6,0xe1d1479036d62179,0x8d6e1d14f3d0cc6,0x4d7d0cc6e1d140cc,0x1d1bd4790cc6e1d1,0x392e62b915382e6e,586055315497280]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 2) (nx := stop_x_4) (decH stop_P_5 12 [58287540147201]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 16 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[247,280,285,236,221,214,290,295,288,284,283,306,296,304,282,308],[278,298,299,300,281,301,302,303,307,286,289,312,313,279,305,309],[310,287,97,276,291,246,311,292,294,117]]
def stop_d_6_0 : List (List Nat) := decS stop_W 60 [0xcb38727d9604d387,0x621718d503727d95,0x9001d36f0d147903,0x3727503b0d3a7147,0xd5033a7239713d50,0x4c63c14790362713,0x941946d037147903,0x33a7239446d03623,0x239419dc36275dc0,0x7c5ea62177c50ea7,0x2e62150ea56d6217,0x62175ea2a621750b,0x490c2e62114d50ea,0xa62177c500a7214,0x621750a2a62177c5,0xd1750372114d500a,0xd72295039abc722b,0x5033bd7229150324,0x6211c60324d72291,0x389abc7239738ec,0x5037f9217532a725,0x2177c53597223d17,0x3592a7217506a597,0x621d95028d372175,0xd7d9503721753e7d,0x4d7217d2e5037266,0x39177c3621503ec2,0x48d72177c38d5372,0x178b7c5372177c53,0x4bd6218b50356d72,0x217510df1d621703,0x10d6a62175f1d2a6,0x6a721756a2a62175,0xe917506a62e91750,0x8b506a717506a3b6,0x362e917510d37217,0x510d33b6e917510d,51202271389463]
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 16) (nx := stop_x_5) (decH stop_P_6 85 [0x4340405340937039,0x1813281013643043,0x4a15313131010108,0x898937907901012,0x9923123101801013,0x92c91231b92a9123,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 60 [0x532a3b7e917532a6,0x5bd717532a3b6217,0x7532a6bd7217532a,0x2a9a627d9532a621,0xc72178b532a72753,0x5039abc7217532ab,0xb7239150303d7239,0x150303d7e9175033,0x7218b14d503739e9,0x9abc72114d503e2e,0x234d17503725033a,0xbd50371c97bd5036,0x371750376d62178,0x9bd15036234d1449,0x3096233d15030972,0x391938096211961d,0x4d30962abd150362,0x3911935909721194,0x97218c5030d0972,0x309bbd72b911953,0x623911930d096215,0xd3097239198c309,0x43d119536239119c,0x34a6254d11930962,0x72f2e15036243d15,0xd03097234d150309,0x6217a506a62b9158,0x7968d6217a72d06a,0x6f4d147903622914,0x3d50cc71479005d3,0x362147906a6214f,0x61479033b6e91479,0x79082d624790386d,0xd36e1d1479036214,0x79003ecc61479036,0xc6e1d214790cc721,0x36dcc7e1d14790c,0x1479036dcc621479,0xcc621479f3d0cc7,2182973]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 16) (nx := stop_x_5) (decH stop_P_6 140 [0x54949649120e9131,0x9a95591595d9b999,81082477300784796,0x1012010210916261,72638205173715225,0x3409371014025192,0x907320201312010,0x7305a30703934093,0x293707310a69f929,0x34042904297a696a,6625998908989760]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 60 [0x8d6214790cc78d7,0x21479013e62140cc,0x790fa621479023e6,0x34b6ba1479036214,0x624790315d614790,0x294193721479050d,0x223d2945037f9239,0xd722960d464d037,0x41930d622948c503,0x929419302d723929,0x1d72291503b1d723,0x3d450387211c603b,0x362e94525d03722,0xe94506a87e94525d,0x383b7e94506a862,0xa62112d7c536e945,0x14533e062112d506,0x5037223d14190372,0xfc35d503623de914,0xc030d62150343e62,0x21488d030d623948,0x9596d072145053e6,0x195f7d09b798d141,0x9b721195f7d9b621,0x3e1450623914c0d0,0x9b62b914509b726,0xd6e948c50362fc15,0x1906a72141910df1,0x7e9141906a62e914,0x10d362e9141910d3,0x91419033b7e91419,0x3e6214c0d88d037e,0xcbd48c5036245037,0x50371d7ba48c5036,0xe62fc50371d62b94,0xd4c0d50361450383,0xd72b91419a6d37db,0x53b1d62b91195311,0x2b91534a11d72119,143138084006]
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 16) (nx := stop_x_5) (decH stop_P_6 123 [0x1234324697417034,0x1aa0219a3202013,0x6310201310903018,0x181812812140205,0x106101603901a31a,0x301030201012020,81082462805033217,0xa2191010ba426201,245553692]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 37 [0x14506a721593e036,0x6a72fc1506a6222d,0x91506a622de91450,0xd372b914506a7fce,0x4510d37222d14510,0x22d14532a722de91,0x2a722de914532a72,0xd145033b72b91453,0x3721503b1ddb722,0x503a3e7253d34d15,0xd72199535b6234d1,0x50374d6219950374,0x3eb6215ab03eb721,0x21503ebebd7215ab,0xd037233d150384d7,0x15a6d0372b6d14a6,0x72b91450b3e7253d,0xda8d72b6d150311d,0xd1503a8d721403c6,0x721503c6d11d7253,0x3fbd721503b1d84d,0x714603fbd6199460,0x3d6d72b91603d6d,0x721603d6d62192d6,0x11d72b9158d0311d,559955309]
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 16) (nx := stop_x_5) (decH stop_P_6 39 [0x1191010101202020,0x3a252a191601910,0x560b13afa32a0651]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 217 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[247,280,236,290,214,285,221,243,288,266,289,284,218,48,96,97],[250,264,277,242,117,272,291,230,138,283,241,286,295,296,123,281],[151,240,119,106,213,44,235,251,226,369,379,246,440,445,464,299],[155,216,148,324,328,329,332,340,377,380,381,382,384,385,404,405],[406,427,433,434,259,495,298,303,217,219,223,310,311,233,237,325],[330,333,334,341,342,345,346,347,348,349,350,351,352,354,355,356],[357,358,359,360,278,367,373,245,220,386,387,389,390,391,393,398],[407,102,252,273,430,255,431,432,112,438,439,441,446,448,454,459],[460,461,462,463,469,480,486,489,493,496,497,300,301,302,215,304],[305,306,307,308,309,224,227,228,229,312,313,314,316,317,319,320],[321,322,323,326,238,327,331,335,336,337,338,339,343,344,353,361],[362,363,364,365,366,371,234,374,375,376,279,383,388,392,394,396],[397,400,401,402,403,408,416,417,418,419,422,423,424,425,426,428],[429,256,257,435,436,437,442,444,260,449,450,451,287,262,456,457],[458,465,466,467,263,468,470,471,472,473,474,475,265,476,477,479],[481,482,483,484,485,487,488,490,494,498,499,500,501,503,504,505],[506,507,508,509,274,510,512,513,231,122,232,315,318,185,239,368],[370,372,378,244,395,170,249,399,409,410,411,412,413,414,415,420],[421,253,178,258,222,443,447,261,452,453,455,208,478,267,491,492],[268,502,269,270,271,275,511,514]]
def stop_d_7_0 : List (List Nat) := decS stop_W 40 [0x5cb387217604d387,0x3827d946cb388217,0xe6d037217d9604d0,0x721718d460382175,0x50394d72118d4603,0x38217503b8d7217,0x40cd0387217d95cb,0xb8d724503894d721,0x5d14bb0362141903,0x7903714bb055d364,0x21451cd0372170d4,0x1750362145032cd7,0x937f0d17a6036f0d,0xd1450387f0d14506,0x1d36175001d36f0,0x14506901d3717a60,0x3d0d7145001d387,0x2174503b0d821479,0x3b0d8217503b0d7,0x144903b0d7217449,0x750372113d450372,0x728a75033a72398a,0x7d95038217503c8d,0x3621713d503728a1,0x37175034c63c1750,8879162512]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 265 [0x204dc2024a0e9202,0xdc6b02ba0ba0ba04,0x4a2310212dc06bb9,0x242434204a224d0,0x4a204a04a43024d4,0x2023104a016b0531,72910475842618528,0x802290603a16912,0xa424592425942404,0x207927904234d02c,0x4240259479027904,0x26206204244d0262,0x244d6034d2906f90,0x401020604022a02a,0x4d0ec20ba2ba2342,0x2308b64040403025,0xfc4040464d059020,0x3941531574d02ec3,0xd64d210994199414,0x402420200d040474,0x3043902021909919,48]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 31 [0x49034c63c1449036,0x34c63c1421d03614,0x213cd450371421d0,0x309621503b0d097,0xd61503094c63c15,0x40380d4c63c14038,0x2d03728a17a50371,0x3c17a603628a17a7,0x16039c617a6034c6,0x7903716039c4c63c,0x73c1450693728a14,0x145038714506934c,0xe50371450384c73c,0x8214503d3e7214c3,0x3b0d721419503b0d,0x4503b0d3a7239450,0x50382398a4190372,0x446d50372141946d,0x34c73c1419503721,1317200]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 161 [0x302304023230323,0x24040b930193234,0x4394040240439404,0x26060b932392b942,0xd0294d84d6010609,0x39294d0262604284,0x6541312020626020,0xec30230202060205,0x10b4da4d2023010d,0x30460c4d01a4d206,0x3893046b4d0c4d02,0x193000d23000d02,421533954]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 48 [0xc8d4a7214e3e5037,0x73c145034a721403,0x9946037145034a4c,0x3619946034c73c1,0x814bb034c63c14bb,0x75dc03721745dc03,0x37217449dc03821,0x15dc0309721449dc,0x37214cd45dc0382,0x195dc038214f3edc,0x4a7214195dc37214,0x5cd5dc0382145dc3,0x4e72145cd5037214,0x3945dc0372145030,0x365d7245dc033a72,0x214490365d721750,0x8d503721450365d7,0x7239750300d7217d,0x36cd72750300d3a,0x721419d8d0372145,0x90300d721450314e,0x721450324e723941,0x79036c75c2147903,0x7275d81d46037214,0xe8d44e7234e14603,0x14654e3e8d721463,0x50ea727cd1450372,0x22914490ea722917,0xea7229171c60ea8,0x29d9460ea72171c6,0xea8229460ea9a72,579967302]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 268 [0x2304202020230206,0xb902020392023020,0xa20405a03b930303,0xd2432045912012f,0x5a3230230202d4d2,0x4d2020125a302020,0x205a01230d1010e,0x30d0232313050f4d,0x499141099420d02,0x9930499304043041,0xd30404124012315,0x4104105010412012,0x1202010130d23130,0xa126010626062023,0x43107a37a0260603,0x40d9043107b0510,0x5491818521e901fa,0x3401e90d4d04194,0x24910b9249824fbd,0x40b94020cd04245]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 38 [0xea872176063dea7,0xa7214490ea872175,0x750eaec72460ea89,0xea7217591d0ea721,0x1750eadb72391750,0x90ea721750ea3a72,0x490ea07d72f6d144,0x62173d60ea897214,0xd144903683d17503,0x93d36175093d3683,0x683d17500a614490,0x4600a783d144900a,0x175093d0a683d1d9,0x3d0a71449093d0a6,0x21500a0961d94609,0xc600a722917500a7,0x7229d94600a72171,0xb4600a821994600a,0x87217500a8722918,0x94600a872144900a,0xec7218b4600a882d,0x7591d00a7217500a,0xadb723917500a721,0x217500a3a7217500,36944658956456]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 275 [0x1ba4191491ba1012,0x54d43104101e91e9,0x51e9811cd4212e91,0x15d05d185e915818,0xd58b01825d18e915,0x1841914135d5e92c,0x41915fc181845d18,0x59b403cd59b15fc0,0x49949949924219b,0x32309b0402420219,0x994994040202da04,0x3230402420240d04,0x202da04202404042,0x49030f9042024040,0x202803404902f90,0x2123123439030452,0x210121412310120,0x5d0102050530f934,72391987189409237,0x304175d2f9524099,0x3150121385d1239,73985]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 60 [0xe0d0a7214500a87,0xa7264e146062146,0x2ac1750372b91460,0x31d0372acd946037,0x972175380972175,0x22917538721d9503,0x975037229d945037,0xd722975033a72392,0x2917503821750385,0x2291750390d8a0d2,0x9503722917d95038,0x822975039a72297d,0x9950372291799503,0xc8229178b5038217,0xc97503822917503b,0x822917503aa82291,0x395d822932d17503,0x9d94490372291750,0x38229144903bc822,0x1c6038232d171c60,0x21c971c60382178b,0x9abc82291764d037,0x1460324d82294603,0x8229146033bd8229,0xab0372178b6063d3,0xc8217fb503882175,0x450389a721750380,0x38ec721761d50372,0x3a72397503872175,0x175a2d0388275038,0x3872175038b2d82,0x882750389a727d95,0x75038bc82178b503,0x89a72d9449038721,0x18b4490388244903,0x89a821449038bc82,0x60389abc828b4603,0x3a8f923917503824,0x7503a5d7f9217503,33]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 386 [0x404242424202310,0x9054205242424cd4,0x404905234356906,0x1034015921050501,0xa90a91431020420,0x90a90121691434,0x2692050d0254009,0x1505105056906905,0x31304fa095d10503,0x1a910a914905101,0x4902049a90692405,0x9040404a91a904ab,0xa0434a9592591594,0x34ab294019439041,0x1d92960d491fa034,0x29403a5d49d9fa0,0xd834294034504901,0x90c5d497a83490b5,0xab7a434049027b04,0xb9c5d60d10090b94,0x101243a5d5cd4030,81351783545450802,0x208a20134108a52,0x569169bb5012bb1,0x21a12126a0120501,0x21a91a96b4141491,0x3421412cb1012121,0x20212a9141410cb1,0xd693cb4121342340,0x131531031d5d3470,233811]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 42 [0x3c2d72160d75037,0x72160d4490372175,0x760389728cd17603,0x7260d46039a7260d,0x50e0d372a4d17503,0x37214490e0d37217,0x91d0359821744d50,0x8239175035982175,0x3593a821750359db,0xa72174506a721750,0x39d9450372174532,0xd50372175039cd72,0x7217503bcd7217ac,0x5028d37217596d03,0x5037215028d36217,0x21750ccd37266d17,0x5005d36f4d175036,0x37217d9503a3d817,0x75dcd0372f8d1750,0x3ec82391703ec721,0x78b503ec8217d950,0x3721c97503ec821,0xd72177c5362177c5,0x150356d621750356,0xd0382391791d0372,0x1750f1d72178b591,625722249605689]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 361 [0x3902390141d93191,0x31231341d9339020,0x2941294020412131,0x9414542912941294,0x80d42904269db042,0x4a9401019490d69,0x10503030205e9101,0x2582520415010102,0x2199921081281210,0x4a1e944a43259019,0xd45941010e941994,0x594a994a594a40e5,0x208b9908b034594a,0x40416d06d0f5d269,0x9259991910312103,0x16d0402594395923,0x8a205043906de5d1,0x210316950103405,0x69152690569bb205,0x280405021a419052,0x5d0404080826d505,0x59db3a91015955d0,0x80804341a9592592,0x9a959365d0115d80,0x6d1b0d3a0d101eb5,0xd124321259203133,0x925921346d159225,0xa36d0c0d1eb02125,0x5990141946d21901,0xd540119041e0dd0d,0x31d321d11d101df0,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 39 [0x17510d37217506a6,0x32a72175032a7239,0xa7217532a6239175,0x97d9503723917033,0x503823975039a723,0x917503bc8239178b,0x37239e917503823,0x8e917503639e9175,0x5033b7239175033b,0xd037175033b63917,0x21714d5037217509,0x33adb72114d5036,0x372178b503db8217,0xd95033a7217519d0,0x33a8275033a9a727,0x75033abc82178b50,0x74e6217b5d503721,0x7229d17503721503,0x2d03aa7217503ecd,0x37217503b3d7175a,0x750386d721c5d750,0x5036217517d03721,0x7239d175037217bd,0x503b2d721fcd7503,7319]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 357 [0x30280d320599e999,0xf0dd0d21031356d1,0x261d2951d41d18a5,0x69590d70d2523425,0xd81d71d101de0d21,0x66d26921052a1d91,0xd75d0135db1d076d,0x6d86d10102b1d0b1,72437067475166937,0x1d96d541214186d5,0x4390a6d1a56d404c,0x6a4c1db6d2934019,0x6cd171d41d11d434,0x1d51d521d2400b13,0x242054190b7cd18,0x140b00b91d293194,0x91a1d61d531d2190,0x1325901212050391,0x25985d1045d18040,0x308010213c6d1431,0x1c0d0318cd3159a9,0x5050c6d10101012,0x5159015041452034,0x1d16a401410d1d50,0x459410104591904d,0x14040204d6d4596a,0xd6d4043010401020,0x5315195329015191,0x39214151e6d20191,0x1593039191203912,0x39591a1939591910,0x203913039020f6d,4522251932242177]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 43 [0x527d0372175082d6,0x3720dd175037217,0xdd7d9503821751dd,0xa721799d95038212,0x5039abc721d95039,0x75037241d1750621,0xd6254d1750372b91,0xb1c9750372150324,0x349d7217503d2d76,0x7217520d03721750,0x30baa721759d503,0x372175e2d037175,0x744904dd72173dd5,0x903721744932a721,0x490307d72f6dd944,0x821d949038972d94,0x4dd62199d944903,0x621449032a721449,0x90394e684e144903,0x372144903b3d7144,0x490b4e621a4e4490,0x37241d144906214,0x4e14490372b91449,0x372144903d2d72c,0x49e2d0372144920d,0x218b73d603898214,0xa72173d603d4e898,0x792d60382b946039,11153]
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 261 [0x4301431340242054,90143748697243936,0x1041439124124901,0x1d439cbab4146a34,0x402420104141d1dc,0x14c9410102414c91,0x404121414154d930,0x7d60d26d117d4240,0x924010fb21041411,0x9391935315023021,0x243d940459131311,0x3913915319931939,0x2459104040391fb4,0x299519104105424,0x41014541518a1053,0x534030404914312,0x339019cd23730304,0x9303410104143232,0x140427373030750d,66]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 48 [0x421d0617460376d7,0x23969d45037241d1,0x32a7b7214506a7b7,0x742d2ac150372145,0x380972ac79d4603,0x98215035b0972ac5,0x4503872ac1503590,0x37ca2ac150372ac,0xbd1460372ac81d46,0x982531d03809729,0x3809821531d0359,0xd15035909742d215,0x309721503eb09742,0xd146030982179d50,0x982155dd0096233,0x5038098215b4d038,0x7215038091b8ca21,0x9c3d72161d50309,0x7211953809721503,0x38093a7239503809,0x8a0d215038098250,0x30972150380990d,0x6dd16030972160d5,0x460372abd1460372,0x1450e0d309821e4e,0x30972150e0d30972,0x1953590972144d50,0xa823915035909821,0x3590972150359093,0x962150fa09621da0,0x1503094b6ba15030,0xd0962181d503097,136453]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 285 [0x21202fb021974b9,0x508a18a532991acd,0x52052350c9303030,0x2904505053403904,0xb53501b530505020,0x532504025050201,0x35195329353230a5,0xc20c90a0132900a,0x430400ce1d15300a,0x324240a504f1d23,0x805053421c025f1d,0x12b3101c10143405,0xa0205692c52052c,0x27d0a31f1d032423,0x404327d532343d93,0x504040170757a70,0x535291c90529c915,0x13c32932900a433c,0x432b34c69386910,0x23230504344c3429,0x10430c90c9043043,0x304300a0c201b0a0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 30 [0x503098243d145037,0x1195030d0972b914,0xb0962119509b0972,0x2391190309721509,0x309721198c503098,0x9c0d503098218c50,0x621c919503098211,0x59b0962119530d09,0x9723911930962119,0x309c3d721198c530,0x119c0d5309721195,0x972119530937d72,0x953094a721c91953,0xa09721506a09621c,0x6e91503096215032,0x3b3d0971503093b,0x9621c5d503097215,0xd1503097215082d0,0x96243d15036243,0x2b91503097241d15]
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 281 [0x9840404304054050,0x2d8581010e908e,0x930230f9080f9085,0xc320692c2050530f,0x2d10691069069054,0x90a9150506910100,0x31a341900a430a0a,0x6912d1804051432b,0x9808400a37d54051,0xd030f90808122d8e,0x9101342d06932d22,0x1012b332d1069106,0xd1a383152b31c180,0x3133c18313101342,0x1052d1801047d131,0x990108057d101013,0x90c904053408a030,86289716386829068,0x4300a67d20bcd0a,0x57d47d5c905c9053,0xc909500950c940a0,0x94094304c9300a40,0x303505040ad912dc,1241]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 33 [0x2d097254d1503097,0x1520d0309721503d,0xd096215e2d030972,0x1da0fa09621da0c4,0xa0962ba160fa0972,0xba1da03097ba160f,0x94b6ba1da030962,0x21c9da030971da03,0x94b727dd1603097,0x192d603098ba1603,0x2b916030947d82b9,0xa80d6216f4e03097,0x6ba140380d62140f,0x50d80d6140380d4b,0x7217aa1d50372140,0x7a5037217a503a3d,0x36217a503db72391,0xa609dd368dd17a60,0xd68dd17a6057d617,0x72d03717a609dd57,0x72d0315e7217a05e,0x23917a72d037217a,36809795976631]
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 162 [0x203c9052d50ccd5,0x4043d92930a33903,0x2042023042020c90,0x32dcd40423204204,0x77d404204232040,0x40450303b9030504,0x40142404043904a2,0x10100923904162d2,0x242424ca42ca4202,0x3a24045024240424,0xcd24014240404390,9289776196289566]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 30 [0x16039c62160fa9c6,0xd9c616039c4b6ba,0x721625e09c621605,0x389d62146389d35e,0x372291479362145,0x4545e03721479a1d,0xd37f4d1450693721,0x7903a3d714506905,0xc7214795068d7214,0x914790372147950c,0xd0372147903db723,0xd2147903721479a2,0xd72147903b2d7a0,0x9f3d503821479039,0x2147950378d82147,0xe7903721479068d6,0x62147903cc721455,0x79f3d037214790cc,0xd765e21479037214,8933409656]
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 320 [0x102b901023032020,0x987d02792601b97a,0x1500901791600900,0x6922a0242290602a,0x9297d02604320f90,0x42a7d0262927903,0xa2a7d6097d2904a2,0x1e9152a02a422a02,0x410419141e913a16,0x13b7d1f910102150,0xc2906c61205c22a0,0x61a0601210100927,0x295153a13a63a029,0xa0629072d7909141,0x7d613a792903a101,0x40315631616952ac,0xa11a46a11a6a0b7d,0xf92a13a13a3191a6,0xa1613a16187de92a,0x6229060612f90163,0xdd60fcd290e90f9,0x2a2622a02a0102a2,0xd4dd3dd2dd1dd0f9,0x7de7dd7d1f90f95d,0xdd7d6010101008df,0x1a63a1a291a61ae7,0x95156dd3a2a3a161,0x6a6293a72d790912,0x7929f7d3a791a029,311503210]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := decS stop_W 54 [0x79037214790308d7,0x721479038972a914,0x1479037214fb7903,0x1b721479030c7ca2,0xb214790372147903,0x696a721479030b76,0x721450375e721450,0x6933b7e91450693,0x37214525d037145,0x1450395e721485e5,0x5e37245069386d72,0x14506982d721450a,0x3add72145069fa72,0x7ba1450693721450,0x5bdd03714506934b,0x5d7214503cdd7214,0x506950d724506931,0x37214503ddd7214,0x6069399d72145edd,0xd0387214b5e03614,0x9229141953821464,0x3a8f92392945038f,0xd145038f92294503,0x921450385d8f92d4,0x3722914503a5d8f,0x2d14503822960d45,0x229b9145038f9293,0x603822914603c5e8,0x41c603822960d41c,0xb9141c6038f932d1,0xd8f92291464d0382,0x603822960d460352,0xfdd4603822914d5e,0x3721fdd460372291,0x60e0d38229450e0d,0x60e0d352d822941c,0x2914195030d82294,2]
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 380 [0x615608d1652a7dd6,0xd601095018d22a01,0x1210101238d29028,0x16101a6a61a06010,0x91291ea1695153a,0x2903a1066a048d79,0x131352a58d679079,0x1260106202615610,0x15c0209009261079,0x6c0234092732062d,0x9107c582d0126041,0x1a61a01320920203,0x2791297105060460,0x2906a06a02972d1,0xd026041c7d02796a,81980215158391064,0xd0279126041028d1,0x2d01320920204138,0x279582d101ea1058,0x604158d0229448d1,0x95b9394109022902,0x2deab992db910101,74187949393120153,0x4500969068d698c1,0x1351305103134343,0x5a293093509d915a,0x30100904909030d9,0x494a2d04b98348dd,0x378d23434078d7b3,0x97a9dd04047a4a2d,0x72972977a4920204,0xde918501072b5d42,1081522]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := decS stop_W 57 [0x385d723929419037,0x94198c5038214190,0x30d722948c503722,0x9294193622914195,0x2d82294198c53723,0xd85d72291419530,0x22bd145037214039,0x3eb822914527d038,0xa9d1450372291450,0x37229145f2d0382,0x145030ed72fc2915,0x150372b9d1450372,0xc9d11c60372c9d29,0x460382fc11c60372,0x603b1d822962d1ed,0x29146032ed822914,0x372e5eb9d1460382,0xd5d603721c9d5d50,0x721419f5e5372fc1,0xb02d821419530d2b,0x6e14503721419532,0x372c5d45032b720,0x1d45032b723ed145,0xd3872fc15032b728,0x1450385ed714504e,0x388f921461d5038,0x45038c2d7f923945,0xd03872146ed03872,0x82a4d4503872147e,0x3598821461d50359,0x141961d037239450,0x503821461d03ec72,0x50326e821461d16e,0x21450336e721461d,0x450387266d450387,0x87145005d387f4d1,0x394190387214509b,0x5038724503871d72,0x2394038ec72f8d4]
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 335 [0x278c202050d02050,0x2d10569069069059,0x16901010b2d7105c,0x90a979088d01a90,0xd08010d2d1e4d060,0x2d17069059050dd2,0x91088d101016910e,0xc2d0101079e2d017,0x47070109595d0505,0x5049034909053050,0x90305ea490490109,0x9074900909c49100,0x105047009d902900,0xac49074904909c49,0x7490ac490907490,0xa40090ac9c490901,0xb70d980094027437,0x9169050708050731,0x5030198d08598d06,0xa045050505050750,0x6509071b54050505,0xa8d2370202062620,0x402607a0ea790230,0x4201325101c50290,0x2bdd202add23402,0x3102620602790192,0x202105692c50102,12276229]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := decS stop_W 57 [0x1450387214506a87,0xd03871450383b7e9,0x2394525d03724525,0x6a87239450f1d87,0x239e945038823945,0x383b839e9450387,0x739450383b723945,0x5d5038821446e503,0x37229d450387214b,0x503b3d88214556e0,0x38821450366e7214,0x9d450387214517d0,0x3882145082d8723,0x21450fa87214527d,0x50384b7ba1450387,0x372162d45038814,0x14503eb8821458ed,0xd872145e5d03882,0x145f2d0388214505,0xd7262d460389ed82,0x4bbf5d0614603899,0x372112d591d03721,0xd503db7239112d50,0x72112d5033a72112,0x503d9d721476e503,0x723914e9d0372394,0x6e5037214e9d03db,0x72147c540d372148,0x396e72145040d6a,0x372145a6e0372145,0x45bed03721aed450,0x190382146b6e0621,0x41903a5d7f923914,0x38f921450371d821,0x32a8f91419c0d50,0x39e9145038f92145,0x3723923d145038f9,574428240]
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 281 [0x1020f2d626012310,0x21c8db8d00912092,0x3db8d13d03d1210,0xb3b0113d2c8d13b0,0x2601020602513b3,72623262722627346,0x6023101031260232,0x3491791210207912,0x1ea1031260104010,0x3a93010b93941010,0x41d8d29a172a923d,0x15656127a9121932,0x141245120715029a,0x368362463a932317,0x53cdd23a9323723d,0x2075024272320d8d,0x431412643a937341,0x1905e8d698c34242,0x1913401303431353,0x1793804b370d4345,0x8d68dd5de8d34b03,0x4b3bc379324040a,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := decS stop_W 49 [0xd3a7f9214519d038,0xc6e14503721403a5,0xd7f919906d460382,0x46ab0372994603c2,0x7239116d5037260d,0x1450372116d5033a,0x7239f9d450372d6e,0x14503723914ced03,0x37214f6e50372e6e,0x4d03ec72141944d0,0x21419509b5982144,0x903598214509b597,0x4190359db8239141,0x714195035902d821,0xc50359821407e503,0x372147c535972147,0x4506a5972145017e,0x7e7214503592a821,0x509d035982145032,0x59821ded45037214,0x45030ad721994503,0x7d82145ab0359821,0x37e0371994603596,0x37214503e7d72145,0x7e45037235dc9450,0x7257e145037235d4,0x9030d72fc1501ad3,0x419030ddb7239141,0xd72148c5030d721,0x30d71d72d4d14503,0x145030dc3d721450,0xed3798d141950372,0x9596d09b8141950e,0x212ad19509b72141]
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 318 [0x1538531353035035,0x3412381304801093,0x3123812380123535,0x7159a7019a302531,0x291413c589189071,0x101389f934310535,0x1432974c2903f932,0x2a9db36329319319,83767625837327924,0x343280d373229074,0x36342343297390d2,0x3408028424313434,0xd90d98f5d020f8d2,0x70d90d9807333d70,0x53470d90d907333d,0x110d53ddd50933d0,0x43d15d2d122d510d,0xd618181809d181e9,0x1e9b2d02d10818ed,0x19d5f4d61681443d,73184600217881645,0x6101010104308041,0x192301902308015,0x9d80da20da023893,0xf910501902010202,48]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := decS stop_W 43 [0x9b721195067e9b7,0x50eed9b798d14195,0x7239141909b71419,0xc509b72141909bdb,0x8214509bc3d72148,0x9b721419c0d509b,0x4509b37d7214c0d5,0x6a721c94509b721,0x21419532a7214195,0x19503723948c5037,0xd714195033b7e914,0x1906a723914190f1,0x39141910d3723914,0xc037239141932a72,0x4190371d72394198,0x2391419c0d038239,0x3823914190302d8,0x1419037239e91419,0x2391419033b839e9,0x8d037391419033b7,0x19c0d03db8214198,0xd72141953b3d7214,0x48c5037214195082,0x24198c5030b82d4d,0x5030b72a948c5037,0x8214195077e7248c,0x50372d4d1450302d,0x1950387e7cbd1419,0xd824503c3d71d714,0x371d721450371d02,2921552]
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 373 [0x910edfdd01901950,0x30190829d3020209,0x893040d323040d02,0x1202010da20da023,0x32020101253d1f9,0x10189310f91f9101,0x39d34010893119d0,0x349d339d3149d013,0x181013f98953d389,0xd159d20101ed1353,0x9913205e91010369,0x1010505018a10530,0x10410105089079d6,0x103910501989079d,0x2020102a163d2020,0x263d01083d73d5c1,0x6012502a3d93d050,0x12132d55915943d1,0x2d53d20505910216,0x73d29e2d30260274,0x283d015b01693d0,0x5b5b295b06c1a3d2,0x9d1807c1202010,0x502389d89d121591,0x5130410508931310,0x51b9d061a9d699d1,0x1090790c9d601009,0x99105413090b9d0,0x1050893893196023,0x9105019890a9d104,0x391021057599d103,0xd9d1b3d010713]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := decS stop_W 42 [0xd5037214195097e7,0x41950a7e7fed14c0,0x7e72dbd419503721,0x337d02d72419503b,0x72141950c7e71450,0x19535b72141950fa,0x4b7ba14195037214,0x141953eb71419503,0x9507214195050d72,0x914195038241d141,0x90372b914195372b,0xb6d145037254d141,0x95037214503bbd72,0x1419503d2d82fc11,0x37214190fd50382,0x14503d7e72140fd5,0xd3721419520d0382,0x1959d03721419520,0x37214e7e5037214,0x195e2d038214f7e5,0x3821408e5037214,0x1fd5037214191fd5,0xa723942fd5037214,0x4532a4a7214506a4,0xa3b7e9145034a721,0x1453b3d4a7145034,0xa4a72145082d4a72,0x214535b4a721450f]
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 324 [0x1893530991050410,0x1903910580f9de9d,0x191f9d313391353,0x93153e9d89339105,0x3041054130410508,0xd104105089014105,0x13504105019890c9,0x3041050893131413,0xd959d43890410101,0xa401b3d0941012d1,0x4141090ad1891015,0x915052d589101ad1,0x312ed58901891416,0x8913141040189101,0xd5158969d18937d1,0x1890914d9d10912a,0x2192019201901393,0x1901318060190190,0x3813131371931313,0x7341313753813135,0x9010108907920204,0x47903ad03ad0108,0x8a1053099121279,0x5039130105aa041,0x530410530413035,1056833]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := decS stop_W 38 [0x34a4b7ba145034a7,0xa721453eb4a71450,0xe1450372145050d4,0xa7241d14504a7218,0xc15034a72b914534,0xd4a721428e50372f,0x1450338e72140349,0x48e7214520d34a72,0x258e145037214503,0x3ec72b914503ec8,0x2fc1503ec7254d14,0x8d5038239147c037,0x47c50348d82147c3,0x8d537239147c3621,0x147c5348d72147c3,0xdf1d7214034bd62,0x1450f1d2a7214501,0xa2a72145010d6a72,0x2e914506a7214506,0x506a3b6e914506a6,0xd3821c94506a714,0x45010d372e914501,0xa8145010d33b7e91,0x45032a72e9145032,9364554127216273]
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 308 [0x504130105aa0412,0xa053041313105345,0x1230412310141d9a,0x415aa04ad1aa0710,0x206025ad515aa091,0x2790231329731230,0x5075050401210450,0xeb02050533ed5050,0xa0d8009009263209,0x3434b0d34340a936,0x6830090636009eb0,0x636363a0d623d363,0x20632c0d0363b0d,0x2d0d63d54320452a,0x62d5c52e0d52340,0x1d523702f0d5732,0x376ad203d11d73d0,0x13d21d83d0c3d707,0xd1031d38ad077ad2,0x3c3d1019ad20104e,0xad41d93d43432067,0x3d544b2046c5052a,0xc5229050bad251da,0x234342061d520397,0x81d5232405d3d71d,0x91d2372305cad2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := decS stop_W 55 [0x2a5bd8145032a3b7,0x45032a6bd8214503,0xaa821c945032a821,0xc5d450372145032a,0x3823981d45037239,0x3915037239b91450,0x38268e1450372fc,0x45033b7222d39145,0x22d39e9145038e91,0x3db8fc39e915037,0x2fc1503db72b9145,0x8e8214b5d78e5038,0x398e7214b5d5038,0x37234d1450372145,0x7d03b8e82145a8e0,0x7214503c8e721451,0x8bd5037214503d8e,0x382a91995037214,0x50377d8219906d45,0x6211a5035b721994,0x5035b0c721503d3d,0xb037215ab035a721,0x21503eb897ca215a,0x33fd72b914503898,0x14503eb4fd821450,0x37214503eb5fd82,0x1456fd037233d145,0x38fd72145037fd72,0x8219fd4503721450,0x450382b9145a6d03,0x14503a8d82b6db91,0x72b914503c6d82b9,0x92d5038214503c6d,0x253db9150372b914,0x11d72b91450311d8,0x14503e8e72b91503,0xafd03621503b1d62,533]
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 415 [0x205d3d30a1d50723,0x1f8d23476d27466d,0x375301723052dad,0x9dadd919ad431538,0x5c3d09a5a4303010,0x9171201010bc41,0xa03031d3daad6ad4,0x23b0b5b07372e3d9,0xdbad7ad40bc07e3d,0xad59a034be3d01ca,0x910131010091bc18,0x401a0ead1010130,0xe6d15a2601010101,0x401010509650967d,0xd125a50916ed05ed,0x231279010105a0f2,0xfad0f3d2073707d3,0x20343434049803cc,0x732cc039f3d02cc0,0x4d13031010404040,0x14d04d0bd31314d0,0x9390390310101314,0x915a495043150a34,0x90910105095090c4,0x40f2d125a501bd4,0xd0ad147309349323,0xd43bd02bd109d97e,0xb3d0944bd12bd78e,0x6bd5bd019ed15a40,0x45aa7bd5bd100941,0x94c91404c95aa131,0x4914aed6bd13bd4c,0xdc940940404c9451,0x7bd4bd340a4ad1a,0xc95bed705450c903,0xc98bd50a50950954,0x50ac90a9c5ad2ad5,0x94594101594c9ead,69]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := decS stop_W 58 [0xf8e50371450376d6,0x9e721450309e7214,0xe199460372145031,0xfa719946039e3729,0x1994635b72199460,0x4d72199460374d82,0xa199460372146037,0x3eb819946034b7b,0x2199463eb7219946,0x3ad7219946033ad8,0x19946050d7214603,0x60382149e9946072,0xd460374ad19906d4,0x19946059e74ad106,0x7199460377d67d82,0xd69e71460377d67d,0x3d3d74d724603d3,0x821603d3d74d7246,0x60fa7214603eb3ad,0x72b914635b72b914,0x20d35b721460379e,0x372b914da0372146,0x60389e8214da20d0,0x2146ab3bfd72b914,0xb3eb72146ab03eb8,0x72b9146ab372146a,0xebebd82146ab20d3,0x9eb9146038214603,0xdfd614bb0cfd3629,0x3d141c603814bb03,0x6233d1460384d823,0xd0b9e621451d0a9e,0x1451d03c9e721451,0x82b9192d60311d82,0x37253db9192d603,0x460d9e7253d192d6,0x82b914e9e0372b91,0x1d72b9160347d11d,0x458d0372160347d1,0x14603b1d84d82b91,586013425337202]
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 217) (nx := stop_x_6) (decH stop_P_7 239 [0x23531312fb076720,0x303ca30ca802431,0xde1d20492f3d0202,0xcc024344920492fa,0xca31303b90b90b92,0xb99bd3b983030373,0x49bd30abd3b93b98,0x4050432023abdb93,0x4242302434020243,0x3903973923921242,0x4d32343232324242,0xbd312121214d300,0x13494a2d03032171,0x92d0303031bde1d5,0xd4bbd40cbd4bbd40,0x1424241dbdded4ce,0xbdcbd40303410104,0x77d4140dbd4eed0e,0x403010ebd4101041,2694970161857]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16) ++ stop_d_7_17) ++ stop_d_7_18) ++ stop_d_7_19) ++ stop_d_7_20)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 935 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[247,236,214,290,280,266,96,97,117,218,285,101,243,151,289,221],[288,44,25,48,277,242,250,155,251,85,29,272,185,197,284,209],[264,66,212,241,245,138,109,104,30,230,132,95,281,296,211,15],[291,123,152,252,110,107,98,99,52,112,273,137,148,149,115,22],[106,267,144,147,153,164,283,125,174,93,234,126,128,18,286,34],[119,105,124,462,464,225,475,492,647,657,820,259,103,127,295,213],[120,562,602,730,765,102,177,178,179,299,173,172,116,224,121,406],[134,235,439,443,459,461,463,478,479,493,494,217,156,608,613,620],[163,652,662,663,665,815,824,186,1131,1223,298,300,302,305,94,307],[309,140,310,108,28,316,318,319,320,322,323,325,326,330,331,333],[335,336,19,343,344,345,348,355,356,357,358,360,364,377,378,381],[122,388,396,397,401,410,411,414,415,418,419,420,440,442,444,445],[446,447,448,455,142,465,226,143,466,467,469,470,471,472,473,476],[477,480,481,482,483,484,486,488,495,497,498,499,500,501,502,503],[504,505,215,506,507,508,509,510,511,512,513,515,516,519,521,522],[525,526,527,528,535,545,548,549,550,553,216,573,154,576,583,587],[591,595,603,604,605,609,611,614,158,160,637,162,639,644,646,648],[649,650,653,654,655,656,659,661,666,667,668,669,670,671,675,676],[678,679,680,681,682,683,684,685,686,688,692,696,699,704,705,715],[716,718,719,720,721,722,723,724,725,726,727,728,729,740,756,766],[799,800,801,802,803,805,806,807,808,175,809,811,812,813,814,818],[819,823,830,834,835,839,845,847,848,849,850,855,856,858,866,867],[23,871,872,875,877,878,887,890,912,913,914,915,917,918,919,920],[922,940,941,952,37,953,961,965,966,977,979,1009,223,1027,1057,1063],[1067,1070,248,1128,1145,1148,1149,1150,1151,1152,1153,1154,1175,1184,1190,1204],[1209,206,207,270,210,301,306,308,311,312,205,313,314,114,315,317],[321,324,327,328,329,332,334,337,338,339,219,340,341,342,346,347],[349,350,351,352,353,354,361,362,363,367,368,370,371,372,373,374],[375,376,379,380,382,384,385,386,390,391,392,393,129,394,395,398],[399,403,404,405,409,412,413,416,417,421,422,423,424,425,426,427],[135,428,136,429,430,431,432,233,433,434,435,436,437,438,441,139],[449,450,451,452,453,454,262,456,458,460,468,474,485,487,489,491],[496,514,517,518,520,523,524,529,530,531,532,533,534,538,539,540],[541,542,543,544,546,547,554,555,556,557,558,559,560,561,563,564],[565,566,567,568,569,570,571,572,577,578,579,580,581,582,585,586],[588,589,590,593,594,596,597,598,599,600,601,606,607,610,612,615],[618,619,621,629,630,632,633,634,635,161,638,640,641,642,643,645],[651,165,75,658,660,118,166,664,220,672,167,677,687,689,690,691],[693,694,695,697,698,700,701,702,703,706,707,708,709,710,711,712],[56,713,714,717,169,731,732,170,171,734,735,736,737,738,739,741],[750,751,752,753,757,758,760,761,762,767,768,769,770,781,782,783],[784,785,786,787,788,789,790,791,792,793,796,798,804,176,816,817],[822,825,826,831,832,833,836,837,838,840,841,842,844,846,851,852],[853,854,181,859,861,862,864,865,868,869,870,873,874,876,258,879],[883,884,885,886,888,889,891,892,893,896,897,222,898,899,900,901],[903,904,906,908,909,910,911,916,921,923,924,925,926,927,929,930],[931,933,934,937,938,942,943,944,945,948,949,951,954,955,957,958],[962,963,964,967,969,970,972,973,975,976,978,980,983,986,987,988],[989,990,991,992,1000,1001,1002,1003,1004,1005,1006,1007,1008,1010,1011,1012],[1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1026,1028,192,1029],[1030,1031,1032,1034,193,1037,1038,1039,1041,1045,1047,1048,1049,1050,1051,195],[1052,1053,1054,1055,1056,1059,1060,1064,1065,1066,1069,1073,1074,1075,1076,1077],[1078,1079,1080,1081,1082,1083,196,1084,1085,1087,1088,1089,1091,1093,1096,1097],[1098,1099,1102,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117],[1118,1119,1120,260,1123,1124,1125,1126,1127,1129,1134,1135,1146,1147,1155,1156],[1157,1158,1159,1160,1161,1162,1168,1169,1170,1171,1173,1174,1181,1182,1185,1186],[1187,1188,1191,1193,1194,1196,1197,1202,1203,1205,1206,1207,1210,1211,1212,1213],[1216,1217,1224,1225,208,268,1228,1229,303,304,111,359,365,366,369,383],[387,389,130,400,402,131,407,408,133,141,457,490,536,537,551,552],[574,575,584,592,157,616,617,622,623,624,625,626,627,628,631,636],[159,239,265,100,113,673,674,168,733,742,743,744,745,746,747,748],[749,754,755,759,763,764,771,772,773,774,775,776,777,778,779,780],[794,795,797,57,810,821,827,828,829,843,59,58,238,180,254,857],[860,863,61,182,880,881,882,183,894,895,902,64,905,907,62,65],[63,184,928,932,935,936,939,946,947,950,187,956,959,960,968,69],[971,974,67,188,189,190,191,981,982,984,985,993,994,995,996,997],[998,999,1025,1033,1035,1036,1040,1042,1043,1044,1046,194,1058,1061,1062,1068],[1071,1072,1086,1090,1092,1094,46,1095,1100,1101,1103,1104,1121,1122,198,1130],[1132,1133,199,200,1136,1137,1138,1139,1140,1141,1142,201,1143,1144,1163,1164],[1165,1166,1167,1172,1176,1177,1178,1179,1180,1183,1189,1192,202,1195,203,253],[1198,1199,1200,1201,204,1208,1214,1215,1218,1219,1220,1221,1222,269,1226,1227],[1230,1231,1232]]
def stop_d_8_0 : List (List Nat) := decS stop_W 18 [0x4d03721746cb388,0x821746e6d0382176,0x5cb038217460394d,0x382175cb0372174,0x449cb037217449cb,0x38217d946cb03921,0xb03efd821d946cb0,0x21603095ad72146c,0x4d0388215cb03097,0x21460385ad821460,0xcb038824603894d7,584995218792773]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 289 [0xd000d021010591,0xb24d102d000d14d0,0xb610114d4b04b2b4,0xb124014b0320c4e0,0x21438134d0320204,0x23051ff41f020101,0x2838144d0104b04b,0x9ab9263070239a0,0x9ab99ab99a202013,0xeb960202d70754d7,0x259244d34db99ad4,0x23fb0232064d301,0x23fb20730fb26302,0x4b04c4e24d083030,0x80501808164d0280,0x8a20208a2081084b,0x4b064b020208201,0x79103030793db073,0x4d0184b132105010,0xe4e410150849011,0x84d074d4b1013404,0x1321099102199108,0x974d050102d010eb,0x4e04b6296da0d906,52831022]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 15 [0x394d72145e6d037,0x7214195cb0382145,0x5cb34a7214195cb3,0x38214503b8d7214,0x46030ae7219946cb,0xb03721461ae03721,0x6212ad5036214bbc,0x150ffd362142ae03,0x10e37200e1450372,136272]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 143 [0x3506931534d0205c,0xd031d020307031d0,0x3ea0ea0393174d44,0x94d063054d070707,0xea063ea307130ea,0xd03707073054d07,0x3cb1030d4e94d308,0x4b304b3030cb3179,0x23a4d02304b04b0,0xa23229307da9a303,0x32a6767db03267d,7710815826439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 14 [0x41a603745d145036,0x645d146035a745d1,0xa6055d37145055d3,0x37146055d35a7141,0x1953e4d72143ae50,0xae7214ae46037214,0x4bb03e4d72146035,0xe72170d50309721,0xd40380d72145032,535]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 104 [0x90a0307da4ada4a7,0xe98a03a8930c90c,0x7990090e9b4df4e,0xda0205e0e920c93,0x7070ea0607930707,0x90320e915e30c930,0xa4d05ef4e30e90e,0x7907907917907023,0x79179297951079db,50398982]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 15 [0x36ae72170d6039c7,0x170d450693821460,0xae372146ad069372,0x170d450388214607,0x950382146ad03872,0xd45034a82170d41,0xe72130e45037217,0x970d460382145034,0x3721461cd037219,0x146032cd7214550e,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 202 [0x12d171617905b610,0x1024025e40791791,0xa06904b123179107,0x213161292161bb15,0x7917917969040171,72396763584071569,0x212101d90690151f,0x19079690401eb131,0x9407924594791979,0x9317910792430305,0x79297904b0791791,0x29790735e7957950,0x7907905b60791790,0x5e12179101213030,0x6216262daca21793,0x1312120126205272,1260003660894]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 14 [0x70e37260e145037,0xb7f0d17460372145,0x4606937f0d146037,0x36f0d1460387f0d1,0xd146035a7f0d1450,0x37b71746001d37f0,0x606901d37146001d,0x1d36146001d38714,0x146001d35a714500]
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 158 [0x202055e270202da0,0x210262b590202020,0x65b208926259c4d6,0x2161591262101212,0x13a89d4d1896165e,0xa89e4d16b121018a,0xa60ae4d0d4dc4d6d,0x9202065b02020a60,0xf4d6102622b8a208,81388441098674779,0x16175e2161bb1861,0x9915d1812101805d,0x202615d005df4d6,132699]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 14 [0x3d0d8217503d0d7,0x21468ae03721d946,0x3d0d8217a603d0d7,0x146039ae72145069,0xaae7214503d0d882,0x3c14602c37214603,0x3b0d814602c34c7,0x728a174503821746,0x1744903828a17503,650]
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 244 [0x4dc4d262626262b9,0x12612162b929ab9f,81100564238323744,0x12121212ca23a121,0x1212122d175e65e2,0x690d4d5a0ca02102,0x185e015c0ca5c05d,0x212121212123102,0xdd90132102102121,72597458908516580,72340375003541523,0xd100d13212b0121,0xa5e95e35d25d1010,82701347950536760,0x932b5e0202b9601,0x32d09ab99ab99ab9,0x5d0123135db97101,0x2065d3c5eb9655d4,0xb975d2b9232d5eb9,0x5e070230fb285d59,0x932e5e020101b99,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 15 [0x94603928a1449037,0x1713d4603828a17d,0x460372113d460372,0x371746034c73c17,0x3cd4603728a1421d,0x7b728a145037b821,0x46037b4c73c14603,0xe03728a4631d0371,0x4603b0d0982146ba,44673300207393]
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 195 [0x6ef5e32a5e37030,0x242092082165d084,0xe242d02b21242b28,0x1242d21e5e242dd5,0x2d82b02188a82082,0x2122b8a282bb5e4,0x6ef5e2075d216e21,0x100912b592082121,0x5906e09085d09590,0xe301308208090109,0xd0181046e1836e26,86209275090407986,0x21226e1bb1093201,0x6e110d195d212101,0x2010808009101093,0x1301380108010830,0x30a5d37030b9a5d0,12966749]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 14 [0x3094c73c14603097,0x828a140380d71460,0x7a603728a17a4603,0x3828a16039c728a1,0x460693728a145069,0x38814606934c73c1,0x3c146038728a1450,0x503b0d71460384c7,0x28a14195038214]
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 185 [0x105930b5d3013020,0x2066e56e8013c5d0,0x20208180101d5d01,0xe86e81876e181809,0x169b6ea6e313096,0x90169eb1d5d01c6e,0x256e1bb18f5de5d6,0x918e5d18a6e0186e,0x1b6e0196e0966e15,0x6d6901695c10f5d,0x1806d181210116d,0x69251f10da16d181,0x6971eb026921026d,0x25d0d6e1ebda2132,0x1693101a5d0135d,0x130ea69303f6ee6e,0xd36d01d6e07032d0,0x26d34451f351f032,6409413498]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 15 [0x4503728a145034a8,0x728a45033a72398a,0xc145036214503c8d,0x9946038145034c63,0xc73c141a603728a1,0xa14bb037141a6034,0xa4c73c146035a728,0x21cae46037146035,0xeae0362146dae037,532]
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 166 [0x3551f10710b90101,0x327e060101010130,0x6e45d36d3047e37e,0x55d3099208c0631e,0xc5e27e326d07f6e,0x75d237e07e09903,0x30bb9906de5db5d,0x85d0947e17e04a99,0x30805916df5dc5d0,0xe067e57e80808181,0x830167e30830157,0xe0bb02087e77e808,0x87e0590808020277,0x5b68381816cb2bcb,0xda03030208380861,2250473606]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 16 [0xc0309821746dc038,0x14cd46dc0382146d,0x372146dc03fae82,0x180e6030972145dc,0xbe0362146030be72,0xe721462be0372141,0x463be03721760390,0x5d7217460365d821,0x7450300d82146036,0xd821750300d721,561268995]
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 310 [0x123102b01210152d,0x838a7e97e56d46d,0x6d30131350102101,0x7e23101011a76d16,0x176d381651f76d1b,0xe1da31035012102b,0x156d46d0e7ed7ec7,0x51f090d3151566d0,0x212b7e0851f186d7,0xef7e0590d3215050,0x2063010203530308,0x2325056296da3130,0x4620d3162bec0326,0x16034624320d5405,0x5b623162b41d6216,0x6402b23010325454,0x8e402122b30d4202,0x102b30d2438e28e1,0xd2b30d2325402020,0x38e23102130d2b30,0x260746d0232048e,0x109ab99a348e4206,0x8eb9756db9302410,0x99a259218e42b965,0xd012310409ab99ab,0x797e023243a6d96,0x9020fb328e420602,12315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 14 [0x36cd7214490300d7,0x1421d0300d721460,0xbe721450300d7b82,0x50300d0972146034,0xd8214d8d503721,0x300d4a821419503,0x7239450300d72145,0x1750372450300d3a,0x375c214490375c2,1545683485]
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 161 [0x123102130307a7e0,0x10268e131301268e,0x30131b92951f0199,0x766d0b9313010231,0xe0786d78e0da3030,0x78e07d7ec7e30358,0xea3a51f4086d406,0x51f130b9b6d40404,0xe7e130b94199107b,0x6d08c0f7e3041307,0x8e30609920396db,0x15902b92b92b9a6d,0x259259201259210,85634570315182140,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 15 [0x380d75c21503097,0x75c217a60375c214,0x45069385c216039c,0x385c214503885c21,0x45034a85c2141950,0x75c2199460385c21,0x75036c75c214bb03,0x36c721449036c721,0x15036c09721421d0,36559680703858]
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 172 [0x8302a02a13079020,0x12151d151d490130,0x169012103131082,0x690121026902188e,0x169012102690210,0x7a07059013079069,0x179307a07a05901,85701442687836193,0x808010807930101,0x592725920208303c,0x2101590259259262,0x130131303c059201,0x8301313079079020]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 16 [0x36c9c7217a6036c7,0x8214506936c82160,0x95036c82145036c8,0x82145036c4a82141,0xb036c7219946036c,0x38275d145037214b,0x6031b8ca275d1460,0x214503a0e7275d14,0x4502c3821463e8d6,0xe7214602cfa721c9,558236507]
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 171 [0x591013108212821,0x16902198e0169017,0x90590169016900c0,0x590135907905907,85604681225799057,0x3038790790101013,0x490320708303c03c,0x62d3030a8e3035b0,0xa930a90f9c51f30,0x2020703507079f93,0x630232e51f0d51f7,0x50b8e202a0279032,0x930120329207b230,4347400210]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 14 [0x2c34b7ba14602c37,0xe721467ad0371460,0xd4602c382146036b,0x7214602c50d72181,0x14602c721467be03,0xe727cd146037241d,0x4609be372146038b,0xea821460abe3721,0x17460ea882291746,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 161 [0x9029013010140d01,0x930534930320e90e,0x5a8e05062d1c0234,0x3f93129301349293,0xb40d3013013053f9,0x2040d020b8ef51f1,0x303493130140d31b,0xb52d01890179492,0x6da90c6da90b40b0,0xe6d8d8ec8ea910bd,0xa9cbe8ea9f6d0a90,0xd25921981a8a9790,0x24248f8e4240b400,0xb40b100d2594ec4,0xd4840b17d07d40b4,74139687]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 14 [0x14490ea621750ea6,0x60ea721760ea8972,0x721460ea9a721d94,0x6093d3783d174603,0x30a72175030a7174,0x1d946030a8214490,0xd0a783d174600a72,0x14600a0971746093,38008118053506]
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 313 [0x9e0b72d0b9a299a,0x5907dc6d0b29db29,0x249e39e29e19e0b2,0x3c72dfb259229259,0xc2925917dd6d0b29,0xb7925922969e59e3,0x1d7989e2979e0b10,0x9e29209179141d14,0x82999e8241229847,0x2999e29e6d80b8cb,0x790ec10b030d8298,0x293c05905903c081,0x7df6d102130d2092,0x2402294010292092,0x21021592b592592b,0x21259b9e20a9e259,0x2d0102122b8a2089,0x21282dd9e20c9e28,0x92b92b99ab99a208,0xb92b92b9c9ea9e2b,0x12c02b92b929ab92,0xb9e20fb020201210,0x250201313020d9e,0xb210120202182892,0xe9e2102122b25922,0xe212e9e0ae20f9e2,0x282d0102128a201a,0xae21282d3ae202ae,0xb92d0ca30ca0204,0x925ae0137d01ca01,0x57da9a2d0a947d0a,5134522030]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 15 [0x7500a62174600a88,0xa8972144900a621,0x721d94600a721760,0x4600a87218b4600a,0xa6214600a59721,0xa72141a600a72145,0xc94600a7214fb600,0xd0382ac174603821,0x1746380982174631,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 305 [0x1018413212401241,0x97d187d4177d67d4,0xb92b92b92b9484d4,0xca2aef9e2b92b99a,0x7dca92d297aeca2c,0xe9ae8aeca20967d3,0x2092292092baeaa,0x202c3ae0ae30202,0x229302923277d0ca,0x1212910129129103,0x214ae1ae20202020,0x87d47d10a2dcae10,0x1294010101029209,0x92dae2402092129,0xae20997d57d061f0,0x121210109209202d,0x212ca214040a7d13,0x2c0da2ca24ccaeae,0x32a7d0ca92d290ca,0x301a2d0322930bb2,0x161f24c203009030,0x21012121fae213a,0xd02101b7d19023a2,0x7070be01901601b2,0x840320193392020,0x4e90e916e9019019,0x43805460e9c2d03,0xa0d423402401021]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 24 [0x4603098217503097,0x63882175309621d9,0x2291745038229174,0x7449038229175037,0x3822914490372291,0x71c6037229171c60,0x392291760352d821,0x94603822917d9460,0x8229d9460372297d,0x946039229746039a,0x2179946038229179,0x4603922919946038,0x174603bc9229178b,0x92291c9746039229,0x46039229174603aa,0x460395d922932d17,141591]
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 563 [0x209c2db2d626b96,0x2d29029db2979202,0x296723a0d7076309,0x903229232a290d2d,0x90c90209050be01c,0x7623ba29029d2d0c,0x714032296720296,0x4805405401b0d084,92050065734567049,0xa90a902060a9601,0x398b39a90606c7d,0xd0a90c6dd7d01032,0xd0d7db9020b90237,0xb0db0d707e7d70d7,0xbe0609c0608df7d0,0x58d48d38d28d18d1,0xd68da960d0d2bea9,0x90288df2d0e2d778,0x7010d6da902098d5,0x606a8d0a9601074,0x7070320b8da939a9,0x1c901c8e0302070,0x13c8d0a9060c9201,0xc935ae0790d8e790,0xea90c96c915b6c90,93414593138430779,0x90a90a9101e90a96,0xc91038d408009021,0x90e6da9820501902,0xda9c940c90c947da,0xa9c91c9a8da9048,0x50128898a90a9519,0x20201c7dc95c980,0x9071208908e95889,0x58d0101f6da9020c,0x8e2e8da939a90201,0xc90a96102be4c90e,0x80cba9802025052,0x15bd0d64016a2da9,0x5150838505232c9,0xa57d8038084985c9,0x24923beaa3968da,0x38592a932839809,0x23b8d78d3b6ae1a2,0x52d0832a932e8d89,0xa952d8d0a910e2d4,0xa949898205055be,0x310f2d4081b39a95,0xd1b52d01a8203052,0x61fa98082c8d1088,0x239a949031a82082,0x890931098d4901a,345217027]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 20 [0x6ab0382176063d37,0x3872174503882174,0x7217449038821750,0x4fb6038921449038,0x88217460380c9217,0x460389a827d94603,0x603892460389a727,0x1746038bc92178b4,0x449037f921750372,0x7f9217603898f921,0x46039a82178ad603,0x82160d746038f921,143686384685]
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 442 [0x436be16101c9f8e1,0x16e0d4310101ec41,0x642424640204320d,0x691461d023464240,0x74a0d07a7d404eb4,0x9469f8d4513d03d4,0x4b0d721b91b9124d,0x124216461ac7be46,0xd721594591247e0d,0xd1407d61d1461d02,0xd09d7161d161d67,0x9d39d29d19d4b0da,0x14189d79d69d59d4,0x2346424064240202,0x40777d4017d499d0,0x2d9dc9db9da9d47,0x7024210ac49c1021,0x9d099d0121343124,0x404040404070709,0x10849aa03d080241,0x94083b13d0802aa2,0xc924d2424242424a,0xd4c94c987d414848,0x54148948145a9d59,0x69d40127d4142141,0x12121f9d4e9d1b9d,0x231416be24040f8d,0xaac9d79d97d8420d,0xb432328214e9d849,0x9d893bd9d89d84d6,0xad3727375909594f,0x3ad2ad8be0961ad0,0xe091091709be3273,0x914ad310913213ab,0x6095b6aa0aa59095,0x9109218109109109,0xb594c4591bbe0910,0x409599be2ad41b31,0xbe4509040954ad46,0x989090090091598b,0x890091013ad01015,1424]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 15 [0x746038217609ad37,0x217460e0d382a4d1,0x4903597217503597,0xa821760359898214,0xa1d5038214603599,0xa823917450382174,0x171a503721745033,0xfb50372175038972,0x50372175030c7217,138644]
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 339 [72490965427168178,0xe28a2080201215ad,0x49204249642449ea,0xa45cbe6ad4492492,0xad5ad26dbe272498,0xd9ad8ad7ad727276,0x7cbe2023259232aa,0x3212121492123972,0x1212121492121212,0x9a31019079b96212,0x208c402020209a6,0x41fbe19719019ebe,0xce4040209b0606,0x9009302433924074,0xd403202074bc2071,0x406064e94019071,0x62b9602024369054,0x23240467d0d63029,0x2320292096296296,0x962967e0d626b90,0x9546123163029012,0x203d0aa609623232,0x6259092092092626,0x6213d05a62620962,0x2020502025920262,0x2c7d5065d2d29040,0x2940400ce5075209,159460250261]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 14 [0xa1d50372145039a7,0xec7217503a3d7217,0x217591d037217503,0x7503db7239175037,0x2d0372175033a721,0x7a0d21750372175a,0x50390d7217503b2d,0x39a7217d95037217,137040]
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 554 [0xd029020902907060,0xa69a0202902091f8,0x123101ceb9719b99,0x923ce2ceb99a2320,0x61f67badb9032425,0x6ce595ce4ce461f3,0x99ab99ab99a7ce26,0x3208ce26123169ab,0x9ace9ce67626b960,0xae019009e7907265,0xbcecad609d707637,0x7903dad193cce190,0x419e79620b960790,0x6767fadead638ae0,0x1f561f67ad3c9404,0xbd6c9626596bc66,0x29e1bd010343dce4,0xaece296d45d9ae04,0xd0defceb9020b909,0xcad199b401bd01b,0x709c01de719df7d1,0x8ad0ad4de3de2de1,0x4081dbc81d00bd6,0xde24702076de5de4,0xade9de040468de47,0xededdecde590bde2,0x61f672bd626b9620,0x7901265969b861f7,0x3163bd43aae0439e,0x343fde44bd619ad,0x40ee07420b90b902,0x2420749b81d070ac,0x192059459024670,0xdbae0449e23d023d,0x19023d023da6d55,0xad1ade929d408d04,0x1ee4044bd681d06a,0x5bd20404ee3ee2ee,0xe961f26239d0aa67,0x9596bd26266ee5e,0x975941918d431959,0x9259640910d7ee0,0xf09677bd599ee8ee,0x6590959beeaeea61,0xbd0960960949d05a,0x25927dee29acee28,0x41928d4319feeeee,0xce42c964d2624f92,0x5d229b942b90fe28,0xd1fec9bce4c9246,0x948d38d4d2d2964d,0x9647464209259d4c,0x91d409421ee5de4c,0x209291d29209229,0x716e0d1702b90b9,0x209291d296070706,0x69d58d1040202901,0x1d4042ee6de01209,154662589081]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 14 [0x7503bc72178b5037,0x7503721c97503721,0xb7217503aa76b21,0x74b0e49038217503,0xd82f6d1744903821,0x9038972174490307,0xa721d94490372174,0x8b44903721449039,36578361329441]
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 344 [0x2a209cceaa33daa2,0xaa0920979d68daa2,0x92093eefde7dedce,0x2726262590920920,0x8d5a35a593259259,0x4ee8de33b25989d7,0xb29aabd2599bd259,0xd427bbd22a2dad47,0x262fe2b61f247be2,0x3d2593fe2298bd24,0x7591015905909594,0x3d4fe096301cbd09,0x965fe597dbd5924,0x5af2d43435909592,0x3d6bd0940910d094,0x259266fe27ebd25,0xfb053d2012101fbd,0x2020fb2631b9190,0x19719c61f02059e4,0x7fe4206419cd61f,0x190093024339249c,0x19069e4034ac0ac2,0x676433908fe454ac,0x9612316302901329,0x20202020232363d2,0x8d04069fe7402040,0x40740292092a9d4a,0x63d294048fe7fe07,0x907060240209263d,0xd320202091b9d020,0x9c9d39aa0092333,0x920920209392092,0x9db8d5a323232323,842150461]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 14 [0x49037214b0e49037,0x14490307d72f6d14,0xcbe7bbe214490372,0x1c94490372144903,0x3aa76b214490372,0x721449030b721449,0x17da036214603dbe,0x38982173d460372,0x73d60389721773d6,33]
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 188 [0x61f0fb030303c070,0x20393f61f19c09ce,0xac070171f30071f,0x3734043039319032,0xfb471f20371f271f,0xbafe234043023232,0xf240427bfe20402f,0x326229202020571,0x37dfe303cfe07302,0x20207efe20340432,0x1291610123129120,0x2916121292091612,0x6c96c93020210912,0x1214213232291629,0x43ffe423216189e4,1542416765585]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 20 [0x60389821773d6037,0x7d17603898aad217,0x898217d960389828,0x60389bc82178b603,0xa821c97603898217,0x603ebe721760389a,0x3921fbe46037214,0x946039212dd7d946,0x1d946039a821799d,0xce0362d946030b72,0x8218b46039a82140,0x6039a72146039abc,0x6072141ce0362c94,37867892]
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 287 [0x29c96c9212912121,0x14121292092291c9,0x1341d21241413434,0x163d410184124214,0x1f49148948541232,0x2093624ffe204077,0x2032316342840201,0x1328923232323493,0x145412141d214094,0x3b62049624341412,0x9209026aa6594926,0xcae8208210fe0845,0x9c91a959fe1fe404,0x1d4012040291a90a,0xa828218289209219,0x98320d823a623163,0xe9d3901020920923,0x2092092090239209,0xd4934920090cd101,0xcd209f9de8d2090c,0xd2123a23a249bd20,0x156232563020201c,0xfe20abd2000f2102,0x22b8a205212000fa]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 15 [0x3bad72b91746038,0x3821460324d72176,0x603d2d86b1c97460,0x38212ce460372174,0xc0e60372174620d0,0xaa8213ce46037217,0x46e2d0381746030b,0x37214ce46037217,0x1421d03721c9421d,9361366614439602]
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 251 [0x2421b21b4fae28a2,0xcdbfe22cdbbd22cd,0x521cd1252100f612,0x1b30421a28a26a2,0x525b624046262626,0x9273d202123a28a2,0x871f5be4273d2020,0x59273d3fe273d24,0x259802054143d012,0x3015915901093cd1,0x9591cfe090cbd091,0x94c0959859098590,0xb235909495943495,0x59dfe093dbd09591,0x96590959fa09151,0x9546095b6594040,0x9590943943590959,0x9892043cd2090420,0x1212018a2153d015,0x21efe20ebd212102,0x971f289212121891,0x21b2a71f200f2892,0x4930301203202101,540316451]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 15 [0x4503721421d030b7,0x82169d450372d0e1,0x37b8214a1d5037b,0x145033a7b8239145,0x607b725ce1460372,0x216ce46037241d14,0x38ce72146037ce7,0x82150e0e30972146,0x4d03842d2ac14603,0xc460380982ac146b,42]
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 197 [0x5012302070201201,0x40300f50cc572020,0x71f4790520952940,0x2021931b9299102b,0x102300f109b49b01,0x719400f1203931cc,0x54024093020500f1,0x906934540bc4bc40,0x212421b20190341,0x1212200f15124902,0x395d810d09121210,0x39094995d210910d,0x790b908921892109,0xf304cd193130db0,0x7d3036a3036a2060,0x910320302030190b,0x5cd191019019051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 20 [0x590992146035b098,0xc15030972ac14603,0x460382ac4603872a,0xac14603598f92ac1,0x1460382ac1450372,0x2ac146031b8ca2ac,0x80982146035984d8,0xd035909924631d03,0x1531d03097214631,0x9ce62294631d0372,0x9214531d03721403,0x909842d214603809,0x3eb09842d146035,0x42d215030972146]
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 271 [0xd01932012090202,0xd49020198319019f,0xd075cd4cdb2d016c,0xd101032a06cd31f0,0x313133911901907c,0x9391239019013138,0xb2d0392131391314,0xcd060393129077cd,0xf3035b08cd190328,0xb7d30383d1930700,0x9319302030190119,72923061507265045,0xd190190889011904,0x370190193148909c,0xcd02907c2d0acd31,0x2a06800f0acd3199,0x63080860e950e903,0x95c2d02050568385,0x9035606900f06931,0xbcd13ba019801901,0x936a193193193493,0x9319326a3ccd1934,0x1d3493490ba32931,0xbcd0194cd3593290,0xa00f01d37ccd3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 19 [0x9842d2a91603098,0x5dd00972179d4603,0x146b4d0380992146,0x3098215b4d030972,0x15030972a916b4d0,0x97216030952d7229,0x50380982197d6030,0x8099215038097214,0x38091b9ca214603,0x98f9215030972146,0x9a7d7f92a916030,0x160d460309821603,0x309821b7d6030972,558239245]
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 314 [0x6aba040319019019,0xdcd104935600f050,0x3023029baa00f0ba,0x19492020b00f301,0xf323ecdc00f0232,0xecd01932932adbb0,0xf203019302a32a3,0x7070707030192d0,0xe90e9060e90302a,0x291016120901e912,0x1069d9057cd07050,0x7023270290dc290,0xf0d1a3d93d07a0d,0x9cd5cd0a0d7029dc,0xf107910791ecdbcd,0x312adc70b3ddce00,0xf0f00f012a13dc,0xd1dd0dd070fcd70f,0x919a90dc0dc3dd2d,0x12491093d12ba02f,0xa3d319a901c00f03,0x13131304dd32a737,0x363f931010f09132,0x71fba343f93f9329,0x9ba4dd31b343ba3c,0x319329f929323132,0x3193296290496a19,0xf4919496a4902979,0xa1110f2490490d71,0x6a049294901496ab,0x216dd5dd110f4921]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := decS stop_W 15 [0x5909721450359098,0xa916035909821503,0x972160359098982,0x1503095a72a91503,0x91b7ca215030972,0x21c9450309821503,0x309721a1d503097,0xa621195309621195,0x3915030972153094,2289268505202]
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 283 [0x20a3693932092923,0x32325dd0202a2923,0xcd3722a001d2a232,0x210f2a32accdacd6,0x3737dd76dd2a02a0,0xe91092902a9dd8dd,0x17add12149212191,0xb009023131313149,0x2a0231f0d07bdd0d,0xf029070ddd30cdd,0xd320232020329080,0xdd01d37393d0198c,0x29329329dbfdd30e,0xf2023a3d0193230,0x20270ed279305031,0xb90203020292029,0x9707676307917907,0xf0790db410f7907,0x3fcd707073610f51,0x810f710f1ed67dd7,0xa1932a910fb3d190,0x790a10f796032ed2,0xc10f3ed673b10f0,0x4edf10f3e10fd10f,0xb035ed6306767670,0xd3ed1ed020f0db09,0x2a08dd31120f070d,0xb3d070320f30220f,0x9dd3191dd0bc032a,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := decS stop_W 14 [0x990d7a0d21503097,0x21c9503097215030,0x309aa76b21503097,0x9721503090b72150,0x1460309721460fa0,0x309714603094b7ba,0x9167ad0372167ad0,0x972a9160c4d0972a,0xda030972a9160fa0,10897]
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 154 [0x20f3732dd0193593,0x32adb620f30520f4,0x33dd01932302a32a,0x920f820f2a0720f2,0xadb6ed2a02a262a0,0x2a05ed7b4ed2ed02,0xf2adc07b2a277ed,0x5902a030302a20a2,0xa379ed3038ed0730,0xed0303dc05a35932,85606887103570042,0x6a0106a02030bdd3,0x29ddd010236acdd0,0xd102bed101010e90,0xcedbed02eeddedce,2186960305873]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := decS stop_W 17 [0x960309821da03096,0xa9160309aa82a91c,0x972a9ba16030982,0x603094b8a9ba1603,0x8a91603094b72a91,0x309821c96030989,0x46050d0972181d46,0x37243d1460309821,0xd1460097243d1460,0x972b914603098241,0x46ace0372fc16030,9365656467183649]
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 209 [0x32fd6add31316296,0x32032fd1d00f2020,0xd010793103fd0921,0xeed010a1d2fed1de,0xd20310213a1d0fd1,0x11b1fd102a1d13a1,0x203031790103fdba,0x935700f05083dba0,0x23029edd0badcd12,0x196a0190fdd30130,0x2ba0196a06a0820f,0x20920f310fe71f6a,85610874636732064,0xa151b20f26a06ed3,0xdb20f2ba1b216a2b,0xf202c20f017ed0e,0xe20f201b30329d2,0xba0196af71f29505,0x9e20f62906a29129,0x91083020106a02,613426594097]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := decS stop_W 15 [0xd03098214603bce7,0x1c7d603097214620,0x3098214603cce72,0x21403f0e62146e2d,0x380d72a9140380d7,0x140380d1b7ca2140,0xd0b76b2140380d72,0x6217a50362140380,0x7a60389721472d03,36812087113505]
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 161 [0x93ba049323031323,0x90493ba493513530,0x9313532319ed31b4,0xa01020790363ba04,0x102106a06a208906,0x35673076aed06a0,0xf80030f1f20f056,0x34937360230f3013,0xf9f20f330f36f989,0xf278050180138383,0x725d5d229530f430,0x92292092630f4fd5,0x912912326730720,0x82aa252912912912,130]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := decS stop_W 15 [0x60dce6217a6030c7,0x6217a60357d7217a,0xa72d036217a6057d,0xe7217aece6037217,0x17a6037217a603fc,0x9c6217a6030b76b2,0x72a916039c721503,0x39c1b7ca216039c,0xe621600de39c7216,553884912]
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 153 [0xd8923b289093b51d,0x218290b290b82922,0x222d21181f081f21,0x81f2122d21212121,0x91229ca29ca381f2,0xe229581f481f2720,0x92781f681f572576,0x928282aa20922920,0x8923b289093b51d0,0x21821809109151d2,72997071013504293,0x830f8056730f112d,0x3897364930930f30,0x6108386f912da30f,0x3573076761305b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := decS stop_W 17 [0x39c71de216039c7,0x6b216039c72162de,0x6389d6216039c0b7,0x9382291456937214,0x693a3d8214a1d506,0x3621479503721450,0x3914506938214790,0x693821450693db82,0x145069382145a2d0,0x21450693b2d8a0d2,0x69382145069390d8,44635216]
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 332 [0x12d881f389736493,0x1018081081386f98,0x5fd53a18918981f,0x55fd05b30f070889,0x47910710c30f4050,0x5a0694012310430f,0xf5a00b0ca0a81f10,0xc0ca5ce30f690d30,0x231530f01f30f015,0xdc30f050d076901,0x99b81f50df30f05,0xd050d0dac81f024,0xf056fdb1d0570705,0xf4240f0140f4040,0x81f342d81f505734,0x1f50d7040404024e,0x5e291f191f091ff8,0x8e88e50d5c6e85e2,0x91f6fdb1d5b30f79,0x40f691f591f491f3,0x40f740f640f540f4,0x5c0b40fa40f940f8,0xc104fd4b1d0c40f1,0xf690101393d40f1f,0x5050f1f40f5a0e40,0x10630f46fd014040,0x6907791f69041393,0x69aa690269040f0,0x140f19c1d690403b,0x1f19c1d7d9340943,94854409734952073,0xa0d9aa03b0991f5a,0x5ad90095a240f05,0x4245c250f69d903b,0x43340f19694f9243,0xfd15c06941969342,0x1238fd1024440f07,0xfd5a09fd69045190,26]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := decS stop_W 16 [0x693821450693898,0xa214506938214fb5,0x31b8214506930c8c,0x2145069382145069,0xfa7214506930b86b,0x14603add72146069,0x6937214da069372,0x714606934b7ba146,0xde460372146bdd03,0x7ca14fb606938213,8931785949]
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 251 [0x94540f014040bfd1,0x40f0690404123102,0xaa6902690aa09696,0x3740f19c1d694069,0x350f19c1d7d93424,0xcfdd9545a4f9194,0xf05a0c1d03b025a,0xd903b05ad9025a84,0x4f92434245cdfd69,0x243940f19694a91f,0x1a40f01694196934,0xfd690101efd69009,0x69021b40f016901f,83633462669153537,0x80407fd12131730f,0x180408fd13121561,0x213161292161900f,0x30f100e169040151,0x89fd18830f012921,0x292230f1591d1d81,0x915afd13a1930f01,0xa09aa8040bfd1218,0xe4040405919809a,0x7494450f649d1d81,0x350f450f49d1d849,137]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := decS stop_W 17 [0x315d721426d06937,0x214604de37246069,0x50d714606931b0c8,0x1465de0372146069,0xddd721451d069372,0x2146edd037214603,0xc603882291450388,0x7214603852d82141,0x2914503822914538,0xf9229141c6039f92,0xd8f92291460352d9,148466172839]
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 238 [0x9292496495949d1d,0x2189107089498964,0x8923bd1dcfd14929,0x59404010e88923b,83636761204036612,0x7363f98dfd18a30f,0x92868b91fabf9838,0x2101810f98f98682,0xffd1891218efd189,0xd97b0d0101515708,72551333016203369,0x90849010150131c1,0x140104020e41540e,0x7d9730e8b0570414,0x50fc3d350e40e139,0x98b02323650f8b05,0x270e08b060e8b57a,0xc91208b9911d8b99,0x80e750f1c91f4902,0x9050a93850f1d3d3,0x91a0402092950f1e,0x91fa90a950890a9f,0xa49a9f9a94f91a3d,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := decS stop_W 19 [0x4603822960d46037,0xb9146038f92932d1,0x72291b7d46038229,0x20d038229460e0d3,0x2914503598229146,0x98229141c6035992,0x35952d92141c6035,0x6035995d82291460,0x7229141950382914,0x14534a7229141953,0x3a72392945037229,0xd4d1450372294503,0x4503821450385d72,168632977]
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 314 [0x3750f60e54951b1a,0x1a11a4951a950f31,0x1a10280e170e811b,0x90111d81511a1491,0x49fa49521d3da90a,0x3431491010490a94,0xf91fe91f4908a94,0xe5495491b49fa49,0x8915fab50f1a50f9,0x913139fa4939a901,0x390390a9398b0390,0x90d0a3990d8b290e,0x9232339739169739,0xa50f0849020a3923,0xd493493e1d12301c,0x3213c9311c01c3e1,0x2b50f03391049051,0xa49101a810921090,0xdc50f01091313911,0xe7470e7d07070c0,0xf7b0e06a0e01393,0xb39540606e50f0d5,0xe07f50f037a0398,0x4390606060f0e7dc,0xa0e070707070160f,0x940e1070fcf7dc0e,0x950e19508d070703,0x10f1d09c0da09903,0x700a30992039c3d,0xf191beb0e030205,0x401918d260f03955,0xb0a1f390390398b1,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := decS stop_W 17 [0x50382291450390d8,0x9145031b8ca22914,0xaa82291c94503822,0x2d14503822914503,0x2291450395d82293,0x4bb0372146036de7,0x382147de60372291,0x1c6038232d141c60,0x2291464d03721c94,0x2d4603821464d036,0x82146038de722916,148466172907]
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 289 [0x9139360f1c0d0390,0x1928d0303090d03,0xa90390260f39304,0xa1fa90d0ea914019,0xfa908b039030201,0x139e0e1c0d039046,0x3030239a92a1f39,0xd5039a9040190a9,0xe5050511d1e2d0c,0x90395391001e390f,0x90390505f2d011e3,0x511d107b88d0c0d3,0xb0560f3903970e69,0x2390395391090d08,0x8b0398bd905a98d0,0x915050e903020e90,0x890c90c903020398,0x1fc8d018079e1d08,0x1a0e1d80e1cd3d3a,0x660fe1d0201a020,0xc01cd3d10d8d4579,0x30760f1c31c062d1,0x50f120e0e94be030,0x2963020203020398,0xaa032623220e0e96,0x8a0818fa05860f08,0x1a0090fa08fa5930,0x1a894904950a9010,0x3234a1fd0e8949a9,6681]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := decS stop_W 16 [0x460382291426d037,0xa9d146037229a9d1,0x37229146e5d0382,0x146f2d03829de146,0x382291451d037229,0x1e60372291401e60,0x72fc291460382140,0x7d460382146030ed,0x82b9d1460372291c,0x460382c9d2914603,0x2111e50362291ade]
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 232 [0x1a0491a049890490,0x90a90960f1a49089,0x960f49891a894904,0x1a01a0a90a90460f,0x49891a049089490,0x8f9a9fa2021a01a2,0x8fa501905190a9f9,0x90fa19323f9e0e01,0x805a1f5fa0fa80f,0xfa038083fa3fa0fa,0xe021ea914050a903,0xda9080a9760f05f0,0x49249056c0fa062,0x49fa01e5495493a,0x40531e3910a901a,0x1b1a0a90339a9305,0x39026a1f011e5495,0x1ea91401903a1a02,0xa9660f01a9560f02,0x1a0fa0a91aa9080,0x901390404931e391,0x7390a90339a930a,572854838005874]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := decS stop_W 17 [0xd5d5036214bde036,0xb721c94d5d603821,0x14cde50372145382,0x32b821419532b72,0x50390d2b8a0d2145,0xb8ca2145032b8214,0x45032b82145031b2,0x72145032baa821c9,0xde46037214bb032b,0x2b723ed14603721d,0xd46032b721426d03,641]
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 214 [0x1e67630703267307,0x83dba41e01b79034,0x503030a60fba3ba0,0x1f020307070505fd,0xf4390707b60f067a,0x9030393009190c60,0x390391901908a1f3,0x393021902030d60f,0x3901901931d0190,0x60f190205a030219,0xe190190f9190190e,0x9039302190203051,0x190199a1f1931d01,0x11e3941e02040190,0x39061e507b031d50,0x30090403905a001e,0x508890503905a039,0xaa1f496c090aa0e9,0x496c06c02490e60f,0x92496c04904906c0,0x6c051e5496c54]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := decS stop_W 18 [0x3fde7214603ede7,0x821451d032b72146,0x6032b82fc146032b,0x14604ed38721c7d4,0x21e3881460385ed7,0x2197d45038821450,0x31e03621431e0387,0x982145063d388214,0x4503882146063d35,0x214551e038841e21,0xd60388f921450388,0x2146038a7d82148a]
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 264 [0x302371e03b203b6c,0xf90f9071e0f903f9,0x83d1902a60f02190,0x195061e1901971e,0x6c39302030219058,0x1812101801950490,0x70f18181018f60f,0xf69016901690215,0x1414054151070ff6,0x515151d91691d945,0x2963016904015151,0x401350213262316,0x1318138491810414,0x410512151513513,0x1512125151531691,0x70f37d90c51d9404,0xc2499213d9323d91,0x81e1697d970c9910,0xed95d940404040d9,0x90aa089089101091,0x270f4f96b3414048,0x894f94f96b4f946b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := decS stop_W 18 [0x460388246038c2d7,0x214609ad38821b7d,0x359882a4d460387,0x721461d503882145,0x503c3d721461d503,0x88214500ee388214,0x3a3d88214a1d503,0xc821419503882145,0x914503882145038e,0x38db823945038723,0x882450383a721450,8931388675]
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 450 [0x44988991e16b1891,0x370f449449804495,0x181804983b808281,0x76920340a1248a1e,0x210a6932369470f3,0x695a1e6904040769,0x50169b1e7697697,0x1d91695fc1541414,0x570f0570f0210210,0x1d1710670fc1e190,0x170f10e00f7be19f,0x52104040505470f,0x4021ca1f312ba1f5,0xc509925da0504040,0x906901925350525c,0x9d9195b3d19ac196,0x50cc169040404056,0x105140405fc05134,0x9069401013479105,0x321099105da1f10d,0xfd905770f0ea1f01,0x1eb01970f690870,0x45406c1e40590469,0xf404eb46907a346,0x47d1e47fcd4707a7,0x1d104d9469b70f45,0x69d905c70f07050f,0x70393397670f010,0x13050f45e1e0709d,0x40450510d70f1eb,0x101f70fd90e70f69,0xb1ffa1f404054050,0x80f180f080f01410,0xde1ed1e190280f02,0x5b1e81e17070dd19,0x480f380f40404040,0xc051d40f680f580f,0xc57575134504040f,0x69019504050505f,0x569d91dd29d1969,0x51b1f69069040404,0xf06939d01780f690,0x69045880f02b1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := decS stop_W 18 [0x8b2d8a0d21450388,0x14503890d8214503,0x388982a914503882,0x8214fb5038821450,0x50380c8ca2145038,0x38821450381b8214,0x1450380b86b21450,0xda038721460fa872,0x84b7ba1460387214,0x8211ee4603714603,0xb603882162d46038,827727]
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 269 [0xc3b1f40c5d9400c,0x4d9980f410192dd4,0x1a80f0504b1fd90,0xdd900c5b80f05b1f,0x34243424d90d9049,0x941d80f4ebc80f69,0x50694193dd469406,0x9045f1e1eb13bfd4,0x408fd112ed9002e6,0x5040901041345040,0x9406903d0122e690,0xf40c5d9342400c6,0x32e4101993d40ce8,0x2e0502104d946b1f,89466173871144980,0xe6934243424d90d9,0x947b1f4162e4eb52,0x9069419a3d469406,0x6901efd6901ffd6,0x1e13121210150169,0x151515151518040f,0x802e181210169040,0x80910912e121016b,0x22e8aa80868020aa,0x9084081f80f810aa,7529480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := decS stop_W 17 [0x3eb8821468ed037,0xe721426d03872146,0x6e5d03882146032e,0xe71460381b0c8214,0x46050d872146033e,0x3872146f2d038821,0x2145f5d0621451d0,0xd05a72141a6f5d07,0x62112d50362146f5,0x2d6038972144ee03,36628499096081]
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 199 [0x31a06be80f189821,0x6b4932359349892,0x498946b894940401,0x8959406b8b1f32e,0x89040406b8908924,0x2189218910708949,0x6b490203b6b02089,0x2e89498903b49890,0x8310404072e403b4,0x8f9852e181210131,0x98f9848323f98a83,0x408f962e8119804f,0x98040408082408ab,0x990307997810708f,0x2090f0e90e9830c9,0xf290f190f7990e9,0x9967992999490f39,0x67660d129160d291,10053529]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := decS stop_W 15 [0x450372a91603cad7,0x7214503d9d7261e1,0xd040d38214e9d503,0x9145040d38214591,0xa82145040d3db823,0x40d382145040d33,0x45040d38982141a5,0xdfa721aed4603721,0x146035ee72146040,0xd037214da040d372,2180798]
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 228 [0x1f57990708a06101,0x9590f5799012509b,0x99790f690f479949,0x9399499540404547,0x190f36932ab1f697,0x39139c9890f3c969,0x90f1970d8c101393,0x1010290f190690f9,0x39bb1f101012590f,0x310a312119391391,0x79339c93173cb1f1,0x131390f310790f39,0xe951940190269339,0x90f19371d6906919,0x1939196956906904,0x329202a90f697931,0x173b90f13232c969,0x8231321329279323,0x14cdb1f181a90fc9,0x21213a18a2121212,0x2921e3d13a212129,0x160d182121212162,101562639]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := decS stop_W 15 [0x40d3721466ee037,0xf9214195038214bb,0x33a8f9239145038,0x214503a5d7f92145,0x3c2d72160d45037,0x7f92199460382145,0x603c2d72146037ee,0x7f92146035b8241a,0xd146037f9214da03,0xf92146ab03826d]
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 255 [0x232a4d090f820e92,0x373735982e982325,0x92e36382e77a730e,0x92d90fc90fc3dd97,0xe37903437a363639,0xfc3d781e40e0ad82,0xf0343d933931e90,0x30fb1feb1f3992f9,0x5343d97d90a0f730,0x319d950e1ad30303,0x73d91a0f303d9369,0xf48be92e3035323,0x43434a1a0f341965,0x60e5059954dd32ad,0x9524343500c1f50a,0x709904a09356532,0x834a00a91e3ad04a,0x538a2a0f893138c9,0x38313a2e8953838a,0x910913a2e0389389,0x3109109212109210,0x91b2e1353231309,0x921d0912091010f,0x131313098a09121d,30984719438611]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := decS stop_W 16 [0x60389728cd146037,0x92146c1d038260d4,0x46037f9214bb037f,0x362146ed036218ee,0x2149ee0362116d50,0xd50362116d603897,0x72a91dad603721da,0x9d45037271e14503,0x1d8214ced503721f,0x33ad1d823914503d,136272]
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 167 [0x5c2e30353231abe3,0x201c1f1212354ad3,0x8a193e92e92e9820,0x9091e9092098a509,0x9009089323e98938,0x70f0f962964a0900,0x3a0f374a294a60a2,0x31310a674a294a0f,0x614c00a674a12931,0x2c1f574a0705930,0x3da34a532135a0f5,0xf193530376a0f37,0x5a0f10103a0f306a,0x119313793c1f1303,0x304a0f1935303992,54088991061296]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := decS stop_W 15 [0x146037214aee6037,0x7214da03d1d72bee,0x603dee7214603cee,0x36214bb03d1d7214,0xa4d1450372147ed0,0xd503721450e0d372,0x2141950359821444,0x359821450359ec8,0x914503598214591d,585284682889251]
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 245 [0x98a1091091893c93,0x1313131316329210,0x3e930e9b4d0e9079,0xf0496296993e9389,0x7a1e5ad099699370,0x1f5050a5990990a0,0x5a3943999042504c,0x9990e56dd5dd6ad4,0x37a0fd2e19994995,0x9210fdbe190a1974,0x454399410d39943,0xe45a37a994995404,0x7a4040467a365ad2,0x97dd37379a0f8a0f,0x693969f2ee2e7373,0x3230a3390aaa0f7a,0x937a0f393230a397,0x9325c1f693393733,0x7ad3737ca0fba0f6,0x9790393396c1f369,0x1f3970d039239043,0x2e70dda0f3970d7c,0xf397b1e8dd8ad39e,0x9239232339131ea0,0xf3238c1f393390a3,0xe3393399c1f37fa0,28237737458]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := decS stop_W 16 [0x3598214503593a8,0x14503598982141a5,0x359821ded460372,0x21460eee37219946,0x3595b821460fa597,0x8214da0359721460,0x30ad72146030ad89,0x2146ab0359821460,0xd03598214603fee7,0x214bb035972146c1,36565642203192]
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 242 [0x3969205694069024,0x9043936939233969,0xe931969399ddaad6,0x3e69320b0f69339,0x231b0f3932323237,0x32393292323713e3,0x3ac1f0b0f3498232,0x98798583a90c9849,0x1492592b0f8103ec,0x2313239249292152,0x23924c1212bc1f21,0x1212121212121091,0x21add21252123132,0x4960d4134123921,0xf1b0f34960d18231,0x1040120d31494cc1,0x92113e2131c91313,0x282e952092049204,0x2523825921982e98,0x982e9823dc1f3823,0xa791019791971907,817447694]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := decS stop_W 15 [0x9cd7214a1d5034a8,0x214acd5037214503,0x96d037214503bcd7,0x37266d1450372145,0x4d14503621450ccd,0x145037145005d36f,0x1e7235d45036235d,0x2450381e62145038,0x30d721c94501ad38,34871632]
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 220 [0x71930b9479024790,0x7951079079401791,0x57912ce7907911ce,0x7913ce7907ec1f79,0x3101bad6eadacaea,0x3215105167bad67a,0xf4ce08cda037a67a,0x3203931fc1f07770,0x693155ce03505050,0x870f0d30f6ce6da0,0xf7ce6994a60a60a,0xb0f070706970f0e3,0xd1f6767307032033,0x5070350703507030,0x90720f0479373703,0x7b353b0f0501d1f3,0xcea3934b0f3907b0,0x72d4790b4790bea2,0xc50f4a10f410f794,0xa59194b60f19f50f,0x2d796b0f5b0f40b7,0x9b0f8b0f7b0f40b7,0x59479424597aab0f,122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := decS stop_W 15 [0x39b82140fe195038,0x1419509b72141950,0x4195038214509b62,0xb723914190372391,0x195033a82141903d,0x8a0d214195038214,0xc50382141950390d,0x82148c5037214198,0x371d82d4d1419503,0x1450371d72141950,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 525 [0x94d401979192c0ea,0x707907963030b942,0xa0ea3d1f2d1f3060,0xc102c0130ea0ea0e,0xd1f0ea0194d1f302,0xca8d1f7d1f36d1f5,0xf510f042c40ca40,0xf0ca8a0f319404b1,0xb0f4ca2c3cb0fbb0,0x30c0ffb0feb0f40d,0xca2c0da03431c0f4,0x70f0ca610f0ca2c0,0xf3030bb9a0f3caa,0x193c0f0ea08c402c,0x406123e197190190,0x5407404c0f409b40,0x6c0f305c0f7a4339,0xf045b0f33e01010,0x8c0f7c0fb6d36dbb,0x1ed019b4033e033e,0x7d1e1c0e0a0e13ed,0x2e82eac0f1709c0f,0x5cc0f45bc0f419be,0xf4dc0f5470b1d74,0x404640409b0606ec,0xd0f1d0f0d0ffc0f0,0x9010139b9d1f6762,0x3bd43cb0f046b0f7,0x45413bd4f2e31016,0xb04040343433d0f5,0x9071d40340540749,0x35943690540bc401,0x94343e197370319,0xd0f3424374399243,0x379437a373434ea4,0x5904032432434319,0xc9db0f407b0f4690,0xfc10f710f406464,0x40bc0f4647060fd5,0xf4545d0f47a34647,0x697d0f4d946956d0,0x6504069025050690,0xf5810f045d0f4065,0xf50757569d969e50,0x52535657540404c0,0xf409d0f540408d0f,0x19019ad1f0ea08b0,0x6d0f409cb0e423e,0xbd1f7aad0f43954,0x70547064040cd1f3,0x40409b0f4043060,0x9cd0f40bd0fcc0f4,0x3050707060dd0f43,0x90f1b70f0bd0f020,3977184156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := decS stop_W 16 [0x503821419503c3d8,0x1419503821419c0d,0x2141950302d8fed2,0x50382141950337d8,0x4195035a82a91419,0x1b8ca21419503821,0x9419503821419503,0xa86b21419503821c,0x95030b821419503a,0x3721fe1450372141,0x145034a82142fd50,569]
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 454 [0x40c1e40ea4dd1f04,0xf190ab0f46907a3,0xf45454ac4d10feb,0xffb0f7a4d9469cd,0xf33d3673aa3aa0c,0x47ad90f39e10f391,0x77a343d0fdc0faa0,0x693969aa33d40459,0x1f3ea3594fd0f7a4,0x992e443e194319ed,0xffd1f424fd0f3430,0x40363737a37630e1,0x60f160f35935a359,0x93593ec0f3baa0fc,0xe0f343dd0fad0fd,0x43d2e43ea1e1f7a4,0x4f10f197a1c0f47a,0x2400e0f34245942,0xf197070191e0f0ea,0x8d0f4024bc012e0,0x3e0f7a043254074,0x40249b040404e0f3,0x5402401902403402,0x1973703193594320,0x43243242e1f35e0f,0xa7e0f34346e0f437,0x79437a37a593434e,0xc0f47a3243243193,0x4047b7aea8e0f7a2,0x47ae0f9e0f4ed2ed,0x3e42454246be0f47,0x342ed0f45423e1f5,0x105903046ce0f40a,0x305901de0f070590,0x30363e045e1f4e1f,0x360f0f37fe0fee0f,0x4043596e1f4373e4,0xf0f7a03992430943,0x8e1f7e1f083e4071,0xf0fbd10fbd0107a,0x302070307a9d0f7d,0x5707576902105010,0x52540402f0f50cc,0x9b49b1690402535,0xd03931cc1072f0f1,0xf0f1710193f0f180,0x46f0f305f0f7c04]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := decS stop_W 15 [0x34a82145033a4a8,0x50390d4a8a0d2145,0xa82a9145034a8214,0x45034a82145034a5,0x82145034a1b8ca21,0x5034a821c945034a,0x2145034aaa86b214,0x450372145034a0b8,0x72145dcd0372f8d1,0x4503ec82391403ec,8649]
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 329 [0x6934540bc40540e9,0x43404019034e9040,0x3994324992434309,0x437f0f197310319,0xf0f7c3432197c3f9,0x13431934f93480d8,0x80d0231cc1071024,0xaf0f19710199f0f1,0xcf0f30bf0f7c04e9,0x240341e904024024,0x75a4324301902320,0x1973103193df0f43,0xf324373434f9ef0f,0x43410df93480dff0,0xb542407c43193432,0x1f7c0a45479e1f47,0xd47b47b47c380d00,0x201f47b101f47b5e,0xf1075a0091013046,0x3301f0601010ae1,0x7401f5a373be1f43,0x4343992434309434,0x17c0170ce1f17c43,0xf9ce0301017c0210,0x3203931f1d07c70,0x560693195ace0505,0x93107e1ecad09b03,0xee1f390de1f0403,0x1f7dad07b790395,0x1f390601f390395,14647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := decS stop_W 16 [0x147c5362147c5037,0x91d037214532fe62,0x2391450f1d723914,0x4506a623914506a7,0xa8239145010d3821,0x45032a7239145032,0x503823914033a721,0x450390d8a0d23914,0x8ca2391450382391,0x945038239145031b,145692]
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 332 [0xad63079079079079,0xf3890fc9505fade,0x67ead801f6ca0fba,0x5620f1f32fe1f505,0xad901f6307907903,0x3562f1f31f1f505f,0x901f801f03563070,0xa05a01f0693150bd,0x1f080fece7c0f0d,0xa0992039791c01fb,0x180ffce8c0f09904,0x1f03931e01fd01f,0xf0da0111f3011ff,0x400f0deebe3f0f3c,0x990fd70fc40f020f,0x211f3030bbda0f3,0x190b1d19d01fb01f,0x93931f1d1fc104fd,0x11f010101de9c0f1,0x10510511f5a411f3,0x1fc01f1339710fc,0x11f0103deac0f19e,0x21911f811f711f6,0x219210519cc1021,0x4f1f3123f1f71071,0x190a11f0a11f0121,0x4defbe2de4f0f23e,0xfe90f10120f500f,0x1f190190190190ea,0x91581d065c11f0b1,0xd11f43919379069d,0x198c30399439920,0x9379204319379053,0x11f4321d305f1f41,0xd198c30393e4320e,0x320419379053021,0x10404211f070d8c4,0x45b11f07b404f11f,0xa3023930a3e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := decS stop_W 16 [0x4503823914503aa8,0x39e9145037239e91,0x145033b8e9145036,0x3b639145033b7239,0x7214509d03714503,0x4503db8214033adb,0xa8214519d03721c9,0x90d3a8a0d2145033,0xa2145033a8214503,0x50372145033a1b8c,2181981]
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 279 [0x4379021f4393393,0xd39920c11f45a404,0xf9defc0ff01f070,0x11f311f396f1f138,0x30a3e390391f90f6,0xf011f0990f3d70d0,0x97f1f1480fade0d0,0x3d8f1f711f411f03,0xe25f0f5c0f0990af,0x9e70fe40f220f0bd,0x39339399099000e9,0xf0cde1d0f3792030,0x303931811f05a580,0x99f3d03933910f3d,0xfdde2d0f111f04a0,0xf04a911f511f680,0x320f0ede096f0f6c,0x10101059f70ff40f,0xf31012bd6302102,0x32171071672bd6fa,0x14bd05a01f034624,0x30021f454040693,0xf404121f10404793,0xf190ee050393221,0x32031903020390a,0x1d30319032054319,0x354321931930197,0x3024054309f1f319,0x19304af1f1971d30,0x80f0aa5bd6993193,0xf05bf1f675bd6997,41181338865]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := decS stop_W 13 [0x3ecd7229d145037,0x7145a2d03aa72145,0x5d45037214503b3d,0x3721450386d721c,0x39d145037214517d,0x3b2d721fcd450372,0x72145082d61c9450,0xd145037214527d03,525]
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 185 [0x99df1f07880f5ee0,0x990505990990990,0x596bd039909956ee,0x93093219991934a0,0xe194a51903901953,0xf39420f7ee7f0f43,0x404a09393390a980,0x7ef1f5520f08ee40,0xd11f509950ad60f5,0x4a05650295250a0,0x150f9ee04a07ff1f,0xa80f05a7bd64a00a,0x2f055a677bd60a,0x7b80faee04a60a5,0xbee04a00a00a102f,0x202f04a00a50505,0x30990998bd099099,0xcee28f0f4d0f099,0xbb99c80f250f620f,0xf360f19dee399030,0x2f370eee30353d80,39216]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := decS stop_W 15 [0x94503721451dd037,0xfa62a911a5037219,0xc72145035b721450,0xba1450362a915030,0x145ab037145034b6,0x3897215035a8972,0x21c94503898ca215,0xd450372145c1d037,0x291e1450372162]
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 268 [0x939935fee37402f3,0xd0d6307907907907,0xe67d0d603e3c9505,0x2421f32321f505b3,0xd3e0231c3eb3e035,0x299f0f1e0f0da009,0xbb232f1e07fdbdd,0x519cc1020232293,0x1209271071297f0d,0xd29af0f2e0f1920,0x3e2920901209101f,0x2e3e02020902e3ec,0xbf0f3e0f09929920,0xe9902e09fdcdd29,0xf4e0f04a99299900,0x912e0afdddd29cf0,0xd63021021010105,0x7167e0d613e3101e,0x404ef3e624321710,0x39310505f3ed3e03,0x3514e34043204e30,0x24e1027930209404,0x290203902029204,0x969903020702092,0x50970960922e0aa6,0x90521f0970090090,629001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := decS stop_W 14 [0x503aa7214503a1e7,0x37214503eb714fb,0x1450315d72181d45,0x450372145e5d0372,0x721c1e450372b1e1,0x45050d61c945030c,0x50372145f2d03721,0x214ead50372d1e14,9694168326]
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 195 [0x900900909905050,0x19df0f1934a00903,0x5621f29701d36e0f,0xf194a519721f019,0xd0e5a01d29ef0f5e,0x4e2931931930a32e,0x821f5edd290404a1,0x11f5093e50a51e57,0x21f04a295295293e,0xa00acfd02904a079,0x52726242e05a6264,0xa21f27020262620,0x4a0600a5020204a2,0x993029202020202,0xdfdfdd29ff0f7e0f,0x93992930bb9952e0,0x3537362ee0e1932,0x21f399b21f370293,0xf8e0f3993532937c,0x995056ed0abd2001,10027781]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := decS stop_W 15 [0xd1450372b9145037,0x3bad62fc15036254,0xd76b1c9450372150,0x450349d7214503d2,0x5037214520d03721,0x145030baa721459d,0xdd50372145e2d037,0x2199e1e460382143,0x9460382199603897,15852057]
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 282 [0x101fae0f9e0f7b99,0xd57ed0edbbd2501f,0x121ff11f59957b11,0x702f53e602f0502f,0xf24e2599902f802f,0x6f21f29e21f20d21,0x9997b5011d52031f,0xa20f2fe601fbe0f1,0xa02f19753e471940,0x9993e0209950523,0xe0f4b0f990993054,0x61ef0e5701f201fc,0x221fa3e599131f29,0x699231f629992999,0x50543d099699505,0xe69b02f104a34e05,0xf14a71071009063,0xa1018ed0cbd090de,0x1f363e0704a0300,0xfee0f34a30304fe3,0x3dbd093401f5afe0,0xf73e3930a53959ed,0xa503903953093c02,0xf3da34a09393390,0x3534045fe3773e0f,0x53d0534e0530a350,0xaed0ebd201f0f199,0xd02f183ed9099101,0x9099019971071020,0x990996fe0783e09,0x5180cb0817908099,0x8383835383838381]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := decS stop_W 17 [0x603821994603fad8,0x46034fe8213fe994,0x72a9199460382199,0x99460382a9199603,0x8219946031b8ca21,0x46038219906d4603,0x9460367d84ad2199,0x82199460377d8219,0x6030b86b21994603,0x4603fad02e821994,0x35b82141a60fa721,0x14603d3d72141a60,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 286 [0x9805353898313838,0x1303080506083cb8,0xcb01f02fe02f3080,0x9150331f1cb03030,0x615b61b3e0431f1c,85300733931067536,0x1f30531f8023244e,0xc931431889815163,0x93895b6831f731f3,0x354e112f89c93c98,0x83a9653831cb931f,0x98cb212f83834383,0x2f321f82a0f89517,0x1f838232310a9031,0x38412f3cb3b31fa3,0x31fa31f893893536,0x8983153a2e89538b,0x1fc31f8932b0f893,0x21f87983a90138d3,0x1fc31f82323512f4,0x91891808081810d3,0x3838050508908908,0xf0535383612f3889,0x4eba103030301331,83620272796803332,0x903244e010209c3e,0x8905d3e023150502,856]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := decS stop_W 15 [0x6034b7ba141a6037,0x3d624603d3d6141a,0x141a603eb821603d,0x50d72146035fe72,0x26fe1460372141a6,0xe460372146037fe7,0x21460e3dc4d7218f,0xc4d621460c4d5b7,0x21460e3dfa7214da,142909351351]
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 154 [0xf3808080801531f0,0x232812f712f01631,0x8912f01062326320,0x93493588913a0890,0x731f38954e3a12f4,0x389289349349831f,0x1931f38938954e31,0x830208383830830,0x9120910129150809,0x2159121291212912,0x91bed2913a21291,83619657021457042,0x2129121291212091,3994631086385]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := decS stop_W 14 [0x1460fa7214da0fa6,0xa4b6ba1460fa62ba,0x7214fb60fa71460f,0xa0e3d3721c9460fa,0x2ba1460e3d38214d,0xd34b7ba1460e3d37,0x214da035b71460e3,0x35b72ba146035b8,0x2146035b4b8ba146]
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 184 [0x93029231ced2913a,0x2092091ded213a2,0x91eed2913a209209,0x214c3a2910102920,0xf24c203020902910,0x12121e31f213ab12,0x916129123a20210,0x910121212912912,83617936879722642,0x2912910912912091,0x9612912101291491,0x1212129129131212,0x9121210912092092,0x2129109121091212,0x2092121212121091,74017]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := decS stop_W 16 [0x5b9fe8146035b4b7,0x46035bafe8214603,0xc8214fb6035b821,0x946035b82146035b,0x372146035baa821c,0xa14da0362ba14da0,0x34b6214da034b7b,0x7214bfeda03714da,0x4da037214da03cfe,0x214da03efe7dfe21,145111228471]
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 208 [0x2912129121212131,0x1212121210912090,0x91210910910912,0x1020202020092009,0x21312102e3e02020,0x2121f31f21245e21,0x41f10964e1091ba1,0xa009021091091090,0x902092091fed212b,0x910fd2913a20920,0x323233a291010292,0x313213a32313233a,0xe3d102911fd2913a,0x29213132161613a1,0x3d13a31316121316,0x212e3d23a313121e,0x202101251141f2fd,1338]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := decS stop_W 15 [0xc1d037214da03aa7,0x7214603ffe72a916,0x1460382000f14603,0x214603100f72a9b9,0x60372a914620d038,0xba146034b727dd14,0xb038aad2146ab038,0x146ab038287d146a,0x46ab03300f8200f2,0x382146ab035a821,3391178411]
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 202 [0x3130933a31241f3,0x20b4d0090101012,0x12e31f18a1290202,0x125141f12f31f11b,0xa28a23c12f11b11b,0x3233a523233a8a21,0x1491314c1b2e5231,0xe39149390939041f,0xb2efa1095241f164,0xa09564e0913fd091,0xd213a0921d209213,0x3a23a221d2091a1,0xec31424313174e41,0x4e4141320d314313,0x143ec141c2e42417,0x346121010141414,0x413103f3e4310404,0xe6843143441f341f,3431172]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := decS stop_W 16 [0xab0382146ab031b8,0x146ab03aa821c946,0x98287d146012e382,0xd03897214603bfd8,0x214603eb898216c1,0x38982b914603898,0x4bb022e37214620d,0xfd71460cfd35a721,0xbbc1d037146035ad,0x146c1d400f038214,0x72146c1d03500f82,143003759331]
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 210 [0x61324313434ec313,0x541f4141ec413434,0x4141412121094141,0x1314341324641f13,0x12132431343794b3,0x4974e12391491434,0x2f34930101313393,0x2349441f341f38d1,0x32914e3293404293,0x109e12f151b541f1,0x205124e215160d1b,0x91239149641f1540,0x3020208313133934,0xbb020208841f741f,0x1f059020202741f0,0x5e20302020920584,0x2021902031901921,0xe9020905089190]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := decS stop_W 16 [0xbb03742e214bb037,0x6b214bb0372152e4,0xd46038214bb030b7,0xd46039ed82162d1e,0x372146033fd72162,0x60399d62146600f0,0xfd8181d4fb603714,0x3eb5fd8214603eb4,0x7233d14603721460,0x6037fd721466fd03,0x2700f146037214]
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 176 [0x8080808090202020,0x680820208908980,0x404080590098860f,0x9808608090096809,0x1210109009f80f00,0xfa0fa0508521f18,0xe68a20093092092,0x231a892080672e01,0x4e6b4932384e1a89,0x21f4946b89494ba8,0x32394e891a8984e6,0xa49890a9094e1a49,0x951a94e721f49a91,0x21f5495495dcda94,0xaa90022fa90f12f8,0x1f16b891211a4951,0x9a21f16b12016b92,436507144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := decS stop_W 16 [0xf03814ead6030c7,0x3900f82146f2d80,0xf51d0372146f2d,0x1451d03b00f7214a,0xf72c00f1451d0372,0x38fd721451d03d00,0x8219fd4603721460,0x460382b91492d603,0x1460311d8253db91,0x72b91460347d82b9,0xe00f036214603b1d,585399697371668]
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 284 [0x9379019319329030,0x3193193519383291,0xb0ab8aab59059059,0xab4046ab630122fa,0xb790ab6ab0846ab6,0xb0f9ab840f96292a,0xb222f08a0ab6f96a,0xa308a0322fabf90a,0x1812101080808080,0x5fa53a935fa8b21f,0xfa5fa5a93a93c21f,0xf21cc20f100f240d,0x25156a04dd21f422,0x204d0a41f941f249,0x6a4522f28a230303,0x41fe21f2b41f26a2,0x1f941f2521622f2b,0xcd212525194a94a4,0x1f26a1a28a2026a1,0xba6a251540d04dc4,0x4d0031ff21fc41f2,0x6a0303e41fd41f20,0x12722fa4e2a4e152,0x2a4e24d20f240d25,0xa2194a94e41fd41f,0x822f019ba29b4e26,0x6aba21e192196aba,0x29b4e131f29b4e29,0x996995056296996a,0x5262404623a28a2,35856226]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := decS stop_W 14 [0x376d61c9462e6037,0x721f00f460371460,0x10f0362146010f03,0x210f4620d0382141,0x214620d03310f821,0x10f0362146032ed7,0x721510f460372144,0x3610f71472e603aa,0x7214710f03621460,143899182595]
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 935) (nx := stop_x_7) (decH stop_P_8 132 [0x8988905188980808,0xa095934e503cd18a,0x908615b60916593,0x60a80864a0303020,0x9349393594c09598,0xfa39495922f39593,0x3949339339309359,0xa3ba31e493530323,0x6590a60a50562964,0xa020309054609404,0x6998908969906a06,35536930693785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43) ++ stop_d_8_44) ++ stop_d_8_45) ++ stop_d_8_46) ++ stop_d_8_47) ++ stop_d_8_48) ++ stop_d_8_49) ++ stop_d_8_50) ++ stop_d_8_51) ++ stop_d_8_52) ++ stop_d_8_53) ++ stop_d_8_54) ++ stop_d_8_55) ++ stop_d_8_56) ++ stop_d_8_57) ++ stop_d_8_58) ++ stop_d_8_59) ++ stop_d_8_60) ++ stop_d_8_61) ++ stop_d_8_62) ++ stop_d_8_63) ++ stop_d_8_64) ++ stop_d_8_65) ++ stop_d_8_66)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43) stop_l_8_44) stop_l_8_45) stop_l_8_46) stop_l_8_47) stop_l_8_48) stop_l_8_49) stop_l_8_50) stop_l_8_51) stop_l_8_52) stop_l_8_53) stop_l_8_54) stop_l_8_55) stop_l_8_56) stop_l_8_57) stop_l_8_58) stop_l_8_59) stop_l_8_60) stop_l_8_61) stop_l_8_62) stop_l_8_63) stop_l_8_64) stop_l_8_65) stop_l_8_66)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1060 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[247,236,214,96,266,101,290,97,185,117,66,218,25,85,44,289],[151,109,30,95,209,280,149,242,288,29,79,155,211,251,34,17],[197,132,24,92,241,75,15,23,18,51,110,154,14,26,281,13],[165,137,28,177,234,48,259,8,138,49,50,179,53,245,37,33],[22,107,16,40,204,104,73,175,27,19,535,536,538,539,552,553],[561,193,687,705,98,844,847,854,857,186,308,230,21,45,47,93],[212,52,192,649,54,696,172,173,99,65,267,1140,120,80,1289,108],[298,302,303,310,314,296,342,347,350,374,378,380,385,386,396,402],[409,412,445,446,451,453,459,462,466,467,472,475,479,480,490,134],[519,533,534,537,121,540,541,556,557,562,563,566,567,573,575,583],[585,590,591,592,593,611,612,613,614,127,640,643,644,156,660,666],[158,157,285,713,716,717,718,719,720,721,726,727,728,729,730,731],[732,733,734,743,744,745,746,756,757,762,56,777,171,785,797,807],[818,819,820,821,822,823,824,825,833,838,845,846,848,858,225,868],[872,873,874,875,907,912,913,914,915,936,943,946,960,961,962,963],[964,965,966,967,974,63,64,980,1000,1001,1054,1055,68,70,105,1177],[1180,1184,1185,1186,1191,1198,1208,1213,1217,114,1282,125,205,248,299,300],[301,304,305,306,307,309,311,312,313,316,20,317,318,319,320,322],[325,326,328,329,330,331,332,333,334,335,336,338,341,31,343,344],[345,348,351,352,353,32,354,355,356,35,36,358,360,361,362,363],[364,365,366,367,39,368,369,370,371,372,373,375,377,382,383,384],[387,388,389,392,393,394,397,398,399,401,403,404,405,406,407,408],[410,411,413,414,41,415,416,417,418,419,421,422,423,424,425,426],[427,428,42,432,433,43,436,437,441,130,447,448,450,455,456,457],[458,460,461,463,464,465,468,469,470,471,473,474,476,477,478,481],[482,483,484,485,486,487,488,489,491,492,493,494,495,496,497,498],[499,500,46,505,506,507,508,509,510,511,514,515,516,520,521,522],[523,524,525,526,527,528,529,530,531,532,542,543,544,545,546,547],[548,549,550,554,555,558,559,560,564,565,568,569,570,571,572,574],[576,577,578,579,580,581,582,584,586,587,588,589,594,595,596,597],[598,599,600,601,602,603,604,605,606,607,608,609,610,618,619,620],[621,622,628,629,630,631,632,152,633,634,638,639,641,642,645,646],[650,652,653,654,656,657,658,661,663,664,667,669,670,671,672,673],[674,675,676,677,679,683,684,685,686,688,689,690,691,692,693,694],[695,697,698,699,700,702,703,704,706,707,710,711,712,714,715,118],[722,723,724,725,735,736,737,738,739,740,741,742,747,748,749,752],[753,166,754,755,758,759,760,761,763,764,767,768,769,771,773,774],[776,778,779,780,781,782,783,786,787,794,795,796,798,799,804,805],[806,115,808,809,9,812,813,814,815,816,817,826,827,828,829,830],[831,57,835,836,839,841,842,843,849,850,851,852,853,855,856,859],[860,861,862,863,864,865,866,867,870,871,876,877,878,879,880,881],[882,885,58,887,888,891,893,59,894,897,898,899,900,146,903,905],[906,60,103,909,910,911,916,61,919,920,923,924,925,928,929,932],[933,934,935,937,938,939,940,941,942,948,949,950,951,952,953,954],[955,956,957,958,959,968,969,970,971,62,973,976,977,979,982,983],[984,985,986,987,988,990,991,992,993,994,996,997,998,999,1003,1005],[1008,1009,1010,1011,1013,1014,1015,1017,1018,1019,1021,1023,1024,1025,1028,1030],[1031,1032,1033,1034,1036,1037,1040,1043,196,1045,1046,1048,1049,1050,1051,1052],[1053,67,1057,1059,1060,1061,1064,69,1066,1067,1068,1069,1082,1088,1089,1090],[1091,1092,1093,1104,1105,1106,1107,1108,1109,1110,1111,1114,1115,1116,1117,1118],[1119,1120,1121,1122,1123,1124,1125,1128,1129,1133,1141,1142,1143,1144,1145,1146],[1154,1155,1157,1158,1159,1160,1164,1171,1176,1178,1179,1181,1182,1183,1187,1188],[1189,1190,1192,77,1193,1194,1195,1196,1197,1199,1200,1201,1202,1203,1204,1206],[1207,1209,1211,1214,1216,1218,1219,1222,1223,1224,1225,1230,1231,1232,1233,1234],[1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,78,1248,1249],[1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265],[1268,1269,1270,1271,1272,1273,1274,1275,1280,1281,1283,1284,1285,1286,1287,1288],[81,1290,1291,1294,1295,1296,1297,1298,1299,1301,1302,1303,1304,1305,1308,1311],[1312,1313,1314,1315,1320,1321,1328,86,87,89,293,1344,1345,1354,90,91],[315,321,323,324,327,337,339,340,346,349,357,359,38,376,379,381],[116,390,391,395,400,420,429,430,431,434,435,438,439,440,442,443],[444,449,452,454,501,502,503,504,512,513,517,518,551,615,616,617],[623,624,625,626,627,635,636,637,647,648,651,144,128,147,655,659],[662,665,668,100,678,680,681,682,55,701,708,709,750,751,765,766],[770,772,775,784,788,789,790,791,792,793,800,801,802,803,810,811],[832,834,837,840,869,883,884,886,889,890,892,895,896,145,901,902],[904,908,917,918,921,922,926,927,930,931,164,944,945,947,972,975],[978,981,989,995,1002,1004,1006,1007,1012,1016,1020,1022,1026,1027,1029,1035],[1038,1039,1041,1042,1044,150,1047,1056,1058,1062,1063,1065,1070,1071,1072,1073],[71,1074,1075,1076,1077,1078,1079,1080,1081,1083,1084,1085,1086,1087,1094,1095],[1096,1097,1098,1099,1100,1101,1102,1103,1112,1113,1126,1127,1130,1131,1132,72],[1134,1135,1136,1137,1138,1139,1147,1148,1149,1150,1151,1152,1153,74,1156,1161],[1162,1163,1165,1166,1167,1168,76,1169,1170,1172,1173,1174,1175,1205,1210,1212],[1215,1220,1221,1226,1227,1228,1229,1266,1267,1276,1277,1278,1279,1292,1293,1300],[1306,1307,1309,1310,82,83,1316,1317,1318,84,1319,1322,1323,1324,1325,1326],[1327,1329,1330,1331,1332,1333,1334,1335,88,1336,1337,1338,1339,1340,1341,1342],[1343,1346,1347,1348,1349,1350,1351,1352,1353,1355,1356,1357]]
def stop_d_9_0 : List (List Nat) := decS stop_W 10 [0xb0309821746cb038,0x72146cb03882146c,0x6035ad7214604d03,0x4d72146e6d037214,0x2145cb0372146039,0x35a82141a6cb038,2180811]
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 296 [0x72d707aaa9aaa9aa,0xa952a925cd3a9072,0xd726927cd6cda9aa,0xcd2109cd8cd92d82,0x219261911d20bcda,0x606b503070190806,0xa2d6ccd03070767,0x11d1011918411918,0xcddcd72d13b16119,0xb2d159109fcd14e,0x5cd3739c6a9c09da,0x83fa621ddcd021d,0x70ac06fa3196d934,0xd954085761f3575,0xd0c2dccd5c2d6a19,0x14848625605262ec,0x48484095914806cd,0x1d095900dd4190d9,0x8ead9838581dd713,0xad91fcd807cd131d,0x99a8ead902dd1dde,0x2d05dd4dd3dd79a8,0x67b2d07a2d0792d8,0x895893861f893039,0x6073907a392dd0dd,0x16dd00964b063960,0x1060604961f08460,0x7dd07a61f08411d0,0x202610fc0fc0619,41]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 12 [0xffd37212ad46037,0x37200e1460372146,0x5d1460362146010e,0x3e4d7146055d364,0x2141a603e4d82145,0x2c38214603e4d5a8,0xd46030982170d460,9365653482316144]
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 219 [0xf578dd576aaa6aaa,0x2691958402857b61,0x6d93408376b06219,0xdd786b9389dd3719,0x8d919899d905830a,0x7190d948484783b7,0xdd76a1a709590bdd,0xfdd7191aedd8dddc,0x73c61f7891ed80ed,0xbddadd79dd378dd5,0x899a7fdd397cdd7a,0x63960602ed7899a,0xedddd6048d61f0e9,0x4e61f07060e90e90,0x2a06193ed02a1908,0xa02a01ed20edd9b0,0x2603a315606b0102,0x3d2d61f9075609c0,0x716b4ed6a60f903a,0x9516ab9d9b941841,0x51f95ed4edb9f91f,529644025]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 12 [0x3882170d4606938,0x170d450372170d46,0x1a60382146ad0362,0x2130e460372170d4,0x50e03721460340e7,0x37260e1460372146,0xd1460362146070e,87510078319]
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 289 [0x7ed01526ed11b1eb,0xde2d1216f61f1871,0x1091c90c9009178e,0x12071f1841210179,0x9179edf2d13b16,0x899a1591091c90c9,0x5ed57d2d5bedaed0,0xced01b262f2d0e2d,0xa39eedded560ced5,0x8ed3531b36a06397,0x83739a39d9399ed8,0x939d9358339d931b,0xa361f90f91fed08d,0x8405184b60606c03,0xf94848ded409f914,0x406c0fd7171f8d94,0xfd5af9105185ad98,0xa6afbaa8f958eed0,0x1aa1fd269132313a,0xd192691914184137,0xbc6a86912132fd1f,0x1f2d91271f871021,0x9198240bc833fd37,0x190d94348474848d,0x6a4234fd42591021,0x8fd87fd6fd5fd349,0xfd191aafd839fd49,0xdffd8efddfdcfd3b,72614940351]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 9 [0xd7b82174603d0d8,0x60693d0d8214603d,0xd7214603d0d88214,0x3d0d5a8214503d0,0x828a14602c382146,0x46037b828a174603,10401]
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 281 [0x5fd2323ac23232a9,0x232a92a9aaa9cfd,0x2020e2323a03d321,0x213121233a15acaa,0x8131012121dfd6fd,0x7fdab109fb8471f1,0xeb1eb1fbebefd091,0x21613130e21311b1,0x4571f1309ab013d1,0x1091612121011918,0xb13b1ffd0918fdda,0x72fd8909da023d13,0xe3939fd7a4fd3fd3,0x3d39a899a3899a00,0xc062326223d013d0,0x202033a02028fcb,0x160202010eafd202,0x60101671f6708070,0xaaa9aaa9aa50e40e,0x1f26160ea9710101,0x180e70e43d33d77,0xfa9420490e2a9301,0x261925092971f871,0xe69a9a0e2a926219,0x8171a9c0e11b12b0,0x1ac11916a71f171,0xe791d0e2121353d1,480]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 11 [0x693828a14603098,0x28a146038828a146,0x145037214603b0d7,0xa828a141a603828a,0x10f603728a146035,0x6214603a10f72149,91764469033682435]
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 257 [0xf630803f0e080a90,0x63d01e670160b71,0x31e11b10921e11e6,0x1093b161e051e41e,0x4181e71e0910973d,0x910983d109eb141,0x51309b1e6aa1e91e,0x1d91909713b31509,0x91801e60e13b6a19,0xd909109c1eb1e09d,0xde1ed1e09a899a09,0x3d73d63d53d43d33,0x1b39639c1e897898,0x6c71f89302ef1e0,0x2e39893963965893,0x2e00939022e49891,0xe0906fc009009013,0x4b62e01b04052e42,0x72e0900900904009,0x37d71f34b6a4b82e,0x6d93408309609009,0x57e71f56a0938019,0x90d954085f71f357,0x26090090201b06a1,0xe40e92e190628605,0x991e871e11ed0ea0,0x1972e842e12e92e1,0x21ee0eb0e50e491a,0x852e22e49a1e881e,2094]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 9 [0xe460372146dc037,0xd821460390e7218,0x60300d8214602c30,0x21460300d7b82174,0xd721460300d098,0xc214602c38214503,5]
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 296 [0x9d91414b2ea2e16a,0x81f515081f31c2e9,0xd2ec2e99d9998431,0x6abc14199d999414,0x281f57e2e50406a5,0x757381f535262404,0x2192d91904845460,0xd934837481f36a06,0x5a65a404f2e36a5a,0x1704581f07064643,0x3e7a2ea960160160,0x952a9f2e3a952a90,0x9aa2692781f681fa,0x10101aaa9aaa9aaa,0x3e13ea3d93d03e26,0x261924204c921012,0x81417881f1426219,0x19161a933e141191,0xd101ac1200d13021,0x90403981f04012b3,0x3e2e07b2e64080a,0x7d2e8960c3d60106,0xa393895893a81f89,0x3e09a899a899a397,0xc3db3da3d93d53e4,0x73e63e0439639404,0x1fa803906394606,0x1011907069076016,96]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 8 [0x6037b85c21746038,0x5c2146030985c214,0x603885c214606938,0x385c21450375c214,0x46035a85c2141a60,23585]
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 203 [0x2102169a969269a9,0x6983e20d3d269269,0x9219269192009212,0x21293e1bb1191826,0x2121012121191bb7,0x930690b90280b921,0x3d0b90b90160f90b,0xe1691091091eb86e,0x18709c3e01b3e2a3,0x1191809109f3d119,0x9109119184091210,0x8939890910904d10,0x3d2e3ed3e0398939,0x9493904df3de3d0d,0x9493903949390693,0xf3e604b8f9039493,0x9019084600900901,0x204e069020219080,0x202020202019084]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 9 [0x36c8214602c36c8,0x2146036c7b821746,0x936c82146036c098,0x2146036c88214606,0xa6036c82145036c7,0x2146036c5a82141]
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 193 [99103387494551802,0x69a969a926926926,0x92102169a9692692,0x92126914e2014d26,0x4e169119100d7200,0xb921210121212122,0xf90f9602b930690,0xab178ab8024d6016,0x44e234e169109ab1,0xda40934d10954e01,0x9da1da109121018,0xa397397a390944d1,0x97a393397a393397,0xd014d274e64e07a3,0x9060693944d34d24,0xe60486908f90f903,0x20289b400960184,0x20202a09b294e069,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 10 [0x3a0e7275d146037,0xc37217462c372146,0xa914602c38214502,0x2c38214602c35a82,0x4602c31b8ca21460,0xc3821c94602c3821,1797342722]
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 197 [0x4eb4e348383a4e78,0x719484190698198c,0xe709011946943454,0xe5360500959034d4,0x7390897062573e4,0x749d4ea4e741d376,0xe19c0654d3737339,0x310122905e07b0f4,0x5e025e6015efa03a,0x5022902a065032a3,0x45e659b4e679602a,0xc65e6055e63a3795,0x4e64a60534a75e69,0xa9c85efa64a5609c,0xffa8ab98a095e8af,0x8afa48a88a48ab81,0x52052054d95e8a2,0x1706907601fa0602,413928572959]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 10 [0xc30b8214602c3aa8,0x8217460ea7214602,0x74600a721746030a,0x603098214600a621,0x382174630972174,0x2174603882291746]
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 414 [0x68a679764d81f676,0xfa06796796468679,0xa01fa017019e81f0,0x521daa8baa60101f,0x5269b5ea5e21d56b,0x4dd5e564dc5e564d,0x2691906ef5ee5e56,0x1928b2a9aa269219,0xa9091ff81f2a92a9,0x2a92a925aa28ba92,0x26e2016e28b21021,0x2a92a92036e2128b,0xf191f2a92a9aa28b,0x6e46efb74d5fb291,0x76e58b66e58b2295,0xd9a6e5896e86e58b,0xfb74d5fb6a229252,0xd6e8bc6ed9fbb6e8,0xd907e5d9f6e58e6e,0x2994d84d3723a938,0x74d5056b5f920202,0x5720d32610d70760,0x7062526b950a4d53,0x625353a30d36053,0xacb051da5eb4d01,0xda9020a9020846e0,0x40d40d7071b4d0b4,0x301027e17ed4dc4d,0x557e20302047e37e,0x87e477e67ecb0cb0,0xd50d391f4cb897e0,0xe4cb303050200c60,0x799cbb7e0acb99a7,0x7e6902c7ef4d0e4d,0xd721a91a912120d,0x9e7e312c95213c94,0xc70d1424c952134c,0xd72169c96912c971,0x3bb5e61d1c961d72,0x161db6e56e109c91,0x5d40d10d10d7161d,0xdc91c908ef7e15d0,0x38e28e1418e35d25,0x958e59c90948e4c9,7669059740]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 11 [0x603598f921746038,0x5036217450372174,0x9036217449037217,0x3721741a60382144,0x1746038982a91760,0xfb60382176038972,8564]
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 461 [0xd297276769d92969,0x8e55d29768e29645,0x9691988e29592957,0xa8e98e6919269192,0x92192523b8e25272,0x27c6e219d8ec8e24,0x27e8e2765d272727,0xd249219f8e20975d,0x903d571d309e2782,0xd33d2d6e58959a53,0x330d20d57370b793,0xe19e3722905dc4d7,0xda5d95d85d522929,0x2524953949e39eb5,0x9e71d771d92d7229,0x1d66e16e5c5e69e5,0xb714dd3da3d43d7,0x4d730d41d20d79e7,0x99e89e65d45d15dd,0xee9ed9ec9eb9ea9e,0xd3ae2ae1ae50aef9,0x78cd2f5de5dd5dc5,0x6ed5e581d23491f2,0x5730b13e70e276e2,0xf370b229f7e17e73,0xae4ae5229691f591,0xd722928ae7ae6ae5,0x5381d791f3781d9c,0x14e83e23e80e81d3,0xe68e08e27e73530b,0x1f991f891f370be8,0x9ae5353535b91fa9,0xa930202caebaeaae,0x60e6e5054b509232,0x262c90c9053750d3,0x293dae532b3a85d3,0x62092609504c9352,0x9157157b51251512,0x45eaefae5eae1522,0x3a9352291252b575,0x122930be53770d32,0x36085056c5f92153,0x313a32b95d326131,0x1625265a50453535,0x91fd91fc91f2b717,0x1e5e06d2be1be15e,0xd13106d106d86e15,0x51416d4ae2b75d55,0x236d126d4be53be4,0xd0ba023293f6e219,0x2295be23aa5d3225,176631128873]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 10 [0x94603821746030c8,0x3721d946037217d,0x746039a82b10f146,0x3efd72146039a721,0x82178b4603821460,0x97460382174603bc,540]
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 417 [0x692326be29323269,0x3235d07902369d92,0xd26920592323ab5d,0x92a9f91f291de9ac,0x96e36ef5e5092a9c,0xa1fe95e92c990e2,0xe67ec9a4d53c950d,0xdc9229218ec9e977,0x91d5ae591d0ae591,0x928a1d16d52b16d5,0x9209259509a1d522,0x20e5094e9bcd0922,0x4a4d5e9409419484,0xe409590987e4740c,0x4559094543474739,0x26a81987be419469,0xf5305229152c1021,0x9049519852a1f1a1,0x370d1702a90a9021,0x924a1d52b3180d71,0x85006e53a1f2122,0xd022928e97e10512,0x1580d6ae501ae580,0x82c9029be8bea1d5,0x98698405880d781c,0xf8e88e138e805181,0xabe850505849e80d,0x1f44a1f3c41946a4,0x42a11d219469455a,0x9242452292454092,0xba2b92292baa6e21,0x2ae246d22948ea7e,0x693be246d7ae246d,0x21928be509292292,0x9269192692326929,0x796279269d926926,0x63ae26926958eb7e,0x9be2594be2698ae2,0xaabbe07e21926925,0x27cbe2b928a2b1d2,0x5d2b1d2c98ae4dc9,0xbe252b1d9ae2b1dc,0x24246a1f252426dd,0x6d2692492192abe8,5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 11 [0x603aa86b21746038,0x3621746030b82174,0xd0e14603721421d0,0x97b72169d460372,0xb82145037b721463,0x37b8982141a6037,0x214fb6037b82146]
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 303 [0x9769102916982969,0x9aae290d5d29ebe6,0x697a1f2904291296,0x7fbe69256d695092,0x96952690ce295269,0x9669d9296928a1f2,0x969c979f4dc96297,0x6d2969bae296e5d2,0xe266d69192982943,0xf21925219276d71c,0x21021282192699a1,0x276dcae20f5d276d,0x53766d28027be421,0x4e93e33ec0eaa1f3,0x2ce535353537ca72,0x586ce785ce4ce3ce,0x9069819850505840,0x941918410910911,0x5590945431547ce7,0x6035e4e374194694,0xb70b73978972623,0xce27397497ce6ce7,0x9ce3737b3d53d238,0xaf90522925229ace,0x926541050be3533,0x2923e90e96032131,0x3a122913dae16212,0x1531015a1612b313,0xba209206be233a2,176673657786]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := decS stop_W 10 [0x37b82146037b0c8,0xb2146037b821c946,0xb0b82146037baa86,0x60e0e30982146037,0x98214603c10f7214,0xc1460372ac146030,36584590464810]
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 239 [0x20233a23235b5be2,0xd8a279235b079259,0xa1f28a22ce86d286,0xe2192492428248ab,0x9286d28a28a2acbc,0x7791293ce1bb1217,0x912912910ca1f1bb,0xd7794da1f79bb17,0x9bb7900d229bb790,0x979bb4798294ce67,0x129bb297967900d1,0x121217119ea1f172,0x12121012125ce149,0xf90f960a9019032,0xc4194840cce6016,0x4360090091946943,0x40384d0464309609,0xd07fce01ecedce0,0x37b031de00de619,0x872de8084d1806b9,0x5defa1f4de3de12c,0x81987de6de348783,0x613819369831c869,539677]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := decS stop_W 9 [0xd037214631d03098,0xd214603098214631,0x982146b4d0309842,0x6038098229146030,0x98f9214603098214,0x4503097214603590,33]
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 353 [0x7009059303894d0,0xa9de696d8de02a05,0x3ade06b9037b033,0xf0e0419084009009,0x2a94d04703c4094,0xb1f474095909bde4,0x43cde41946947450,0x9359dce669609590,0x7ede6dde0796796b,0x601b1f0eefdea0d6,0x1f63b909ece66962,0x96d24a656b96b2b,0xee2ee60b96b961ee,0xc030504bde080703,0x6d07070709900a03,0x90d14060b94ee03a,0x901090454c3102c,0xde02defce14010d7,0x1ee59059dde09048,0xee51070f910f9109,0x64c61b94c73154c5,0xd716ee06ee01b91,0xdd6d010c6db6d701,0x593de67604c04ce6,0x6196365636196696,0xe7ee6307df6d6b97,0xb969649a0db9608e,0xec1d64de0de09672,0xb97b949edeb9099d,0x7aeeb90b93b99ee5,0x637d2627d17d7672,0xe35339389326247d,0x30f90739349cde5d,0x30d20d3603b0dd2d,0x57d317d67b6d0737,0x697d87d77d67d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := decS stop_W 10 [0x1460309821503096,0x8972a916030972a9,0x4603095a82160309,0x1b8ca21460309821,0x9460309821460309,0xa86b21460309821c,8931782810]
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 316 [0xd0b30d20db0dcce3,0x72eefdeade1de341,0xd3b0dbee37b0da2d,0xe724de3dc3d63db0,0xc6da6d73eeedeece,0x1fe0fefee327df6d,0xd7dc7db7da7d2fe,0x53fe06b022935e02,0x37b57d026190d070,0xfe604feb9050503a,0x4b1f3b1f04040505,0x8fe7fe6fe13ee0ee,0xb37d07d170718fe0,0xef7d0e7d3afe9fe7,0x37373efedfecfebf,0x347d61616432b37b,0x33a050705e0608d,0x620502290206507b,0x5e6596de62667d02,0x7da0d676d6d07957,0xf45e60ffe653a37,0x6260533a65656b00,0xd6e6d096d56097de,0x1fb98a18d2b96587,0x8040b93b906b1f5b,0x8db96b100fb94080,0x27200fb928a28a01,0xd97d18db94c08ab9,0x23b90300fb9520a7,0x90b9060208de7d05,0x17b1f0306903606,0xf64606b7d400f076,0xf67500f63648b1,0x67964686696b9636,0xb90f7dc7d64c079]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := decS stop_W 11 [0x380d6214603090b8,0x36217a460372140,0xc62146039c7217a6,0x2291466937216039,0x4606938214506937,0x8214606938982a91,143071250067]
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 315 [0x7700f03b99b1f0b9,0xd7d0b9010b902b90,0x1e4338d6ed328d76,0x3734ea3e38d438d3,0xf4a00f900f34800f,0x30e5d1d27c00fb00,0x2441e26a58519519,0xd547ab1f57d00f57,0x924354f00fe00f48,0xfd1d722921926951,0x51e4db1fcb1f5bb1,0x1f744eb3ed1d4d1d,0x40c1ffb1f48d54eb,0xd3719383110f010f,0xd371936934353728,0x37210f37603e1d7e,0x64410f310f3458d,0x8d32c1f7e1d1c1f3,0x61e474c1f3c1f345,0xf4754ec3ee1d4e1d,0xd4710f848610f510,0x7897848095904868,0xda10f910f810f739,0xf3d810f473d13de2,0x28d36c1f5c1f734d,0x10f7210f37d00f57,0xc10f468d7397497b,0x20ff10fe10fd10f,0xa8d98d88d78d120f,0x1eb1e8dd8dc8db8d,0xd0152800f1ca220f,0x8d1812129320f158,0x91c90c90414420f7,0x20f1620f791520f0,0x8d51312b10959147,0xc90488d15a161314,0xba3ba49ba0914c90,0xe00f2093ba7c1f09,0x5998dba09ba09309,1019145]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := decS stop_W 9 [0x930c8ca214606938,0x14606931b8214606,0x30b86b2146069382,0x2914603882146069,0x1460382291463872,0x22914603598f9229]
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 243 [0x9900f679820f79ab,0x9ab759310f679527,0xa8d820f79598c1f7,0x9f8d597791920f79,0x1f79aba20f594790,0xb695bab59095b39c,0x7959379f00f27935,0xf0909d59b8d5b59,0x4a19ac1f094aebb2,0x494a0959c20f4a09,0x9410f60952a00f4a,0x109d09c8d4a094a0,0xf01010f29b00f169,0x9d8d181d20f09510,0x91591591e20f0910,0x10f01110f2c00f14,0x141410914e8d1096,0x1091597040d14147,0x170959029d19dc0d,0x90d0d48474159109,0x39d79975970a8095,0xf612916f20f59159,0x97130f0a00a29030,0xf0a80a0230f0a45,0xa990a19e0d0a1933,0x980990430f997990,0xf0d9969099530f49,0x10949d7990979949,0xc1d121730f630f09,0x49930f997992830f,33]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := decS stop_W 10 [0x41a6038229145037,0x8229146035a82291,0x1c6037229141c603,0x72291460352d8214,0x4fb603821460352d,0x8ca2291460382291,148466172684]
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 327 [0x9039089039059d07,0x30fa30f059d059d8,0xd07d4dc4d0c30f7b,0xfc0dd0dc0d68d7a6,0xf049d39d7d0db10,0xc1f0369d03e30fd3,0x5030503040ff30fb,0xfa9d099d789d79d0,0x390240f49039140,0xf0095914040160d,0x4040600909900a34,0x40404540f440f070,0x60d0290200959140,0xf20f119d0e937e01,0xf089900a050630f,0x3190830f90f90664,0x9d0e947e3730c360,0x36934083730f6e91,0x7040106740f38019,0x57e00a09903cc1f0,0x830f030f129d02a,0x3c51908190290208,0x954085dc1f357575,0xa4ee52a202021956,0x8522905229229d02,0x90ba01840f02902,0x99ec1f0998099099,0x40f0a04960990990,0x795979059790cb09,0xa79d940fa40f0a1,0x2060206070a1b40f,0xf0a00a45979990a0,0xc40f080a00d1ffc1,0xa1d1f00a800a01,0xa1900a07959079]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := decS stop_W 10 [0x46038229146031b8,0x2914603aa82291c9,0x5d822932d1460382,0x1e46037229146039,0x2b7214d5d6037211,0x82145032b7214638,142835319595]
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 280 [0xf1d40f9951d99899,0x90990af40f099e40,0x3d1f2d1f99809940,0x99094a0094a0cb4a,0x92060206089de40f,0xd1851d48994a0a09,0x9d4994841e0d40e4,0x992740f840050f9,0x1f0d0a99150f8499,0xf4d1350f840250f4,0x29860a9d4794840,0x7e1851d9980a480a,0x9991e0d9988a10c,0x90140f4d1f330f99,0x992640f89905d1f9,0xf1f0d0a9980a8990,0xe1899806d1f0a450,0xf930f0a5987910d7,0x80a029860240f450,0x550f57285190780a,0x19584028577d1f57,0x9083702902192695,0x693408650f376031,0x10f486750f380193,0x89709590b9d48487,0x7550f5738d1f7397,0x397497850f7650f3,0x50f70950f0950f07,0xc9dc50fb50f0b9da,0x9540f04f9de9dd9d,0xea0790e90e90095,4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := decS stop_W 9 [0x32b82146035a2b8,0xa2146032b8214fb6,0xb2b82146032b0c8c,0xc946032b82146031,0x3882146032baa821,0x7d4603882146021e,537]
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 222 [0x2a0095902a340f0,0xf0ba02a40404d50f,0xa0baea49603ba9d1,0xe50f797c0ea04a0b,0x7c7790a790679279,0xf7959797cad1f79,0x7791f50f79c9de5,0x790060f79479ea79,0xc05b0703bd1f07c8,0x5b07901907c05b7,0x4aea4acd1f64a079,0x1dea8ea994a064a2,0x90ea79160f0ea4a3,0x790d9d4a094aea40,0x350f4750f8284ea0,0xd47948a831d48ea8,0x4090790840260fe9,0x40360f479150f848,0x94797c8679297948,0x14119148790f9d47,0x910910910910914,0x460f1ed1fdd1f091,0x1f560f1414314109,0x91091c959c9094fd,21]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := decS stop_W 10 [0x63d3882197d46037,0x82146063d3721460,0x1e038841e2146038,0x8f92146038821465,0x1450387214603598,0x388982a914603882,136288]
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 303 [0xc575ee5121851921,0x1e1f0e1f53522912,0x2191695192435754,0x1591414141415141,0x83090c90660f109,0x37353731c3601319,0x3760f61e7e319369,0xf11914141416464,0x1414146910910986,0xda59960f15915914,0x1da5965929597591,0x7597da191da45919,0xb60fa60f590ad709,0x140949119c60f594,0x49760f0920970919,0x60fd60f097091909,0xd7097097094f60fe,0x89489460f394091a,0xf34850fd0dc0df1d,0x34e1f2ad43e1f2e1,0x473660f545560f34,0x9960f49449860f39,0x70ff1d7f1db2d73,0x1d483d23df2d170f,0x370f270f744d04df,0xdc0dc6db6d15d05d,0x470f41ad0adb9dd0,0x870f770f670f570f,0xd3adb70fa70f970f,0xad8ad7ad6ad5ad4a,0x414720f14141aad9,0x4d70f3adc70f13b1,0x1e70f091c90c9041,0x95914320f1f70f59,0x9044ad1414141410,2316]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := decS stop_W 11 [0x460388214fb60388,0xb821460380c8ca21,0x2146038821460381,0x5d0621460380b86b,0x72112d460372146f,0xe146037214603cad,585353536565857]
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 217 [0x5e1f09409080f009,0x9ba0900920903094,0xba25d00901180f0,0x9595ad080f09ba09,0x259cad0a59dabad0,0xd6e1fda1da459659,0x1597959d6dc979ca,0xf596adcad280f59,0x45909bad59759138,0x480fda45937e1f59,0xdad020905909dad1,0x35d5bda590592590,0xd597addad5979590,0x9409198e1f0942ea,0x2d1680f093b580f0,0x990959780f02d090,0xdc94a0960920902d,0x98ad02d094a09e6,0xd1e20f0914141ead,0x91591d20f091099a,0x9709aad109141415,0x9a80f8980f880f71,0xf579e1f57b80f571,0x3837195854519c80,0x719e80fd80f37194,0x934547195830f80f,6778589041]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := decS stop_W 9 [0x40d382145040d37,0x9146040d382141a6,0xa82146040d38982a,0x1450372146040d35,0x38f92141a6038f92,0x4603898f92a91460,63777]
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 253 [0x3ae1f7399a880f39,0x80f7d80f37b80f57,0xf190f739739090ff,0xfad39490f390f290,0x94b980f09390bd2,0x95264e9be1f09e9,0x2091fade909e9090,0x2590f1191bc18109,0xe1f2715171e80f25,0x21912127690f121c,0x1091713de1f17149,0xa131c80f516c185a,0xf2725a120bd15a15,0x92790f2a22a4ee1,0x922a0922a2fca80f,0x5d296890f77a0920,0x39490ad39d7f6d64,0xe1f493a90f990f67,0x90f495493296296f,0xe95967d90f6c90fb,0xf1f6466964596096,0x95ce90f594646590,0xf297107d2915cd92,0xa0f2961292291f90,0x9029429629596db0,0x290db1f1f29db192,0x6963629671a0f615,0x965a6155d2f1f636,0xf98602a0f6465]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := decS stop_W 11 [0xd6037f92146035a8,0x7214603a7d72148a,0x603c2d72160d4603,0x372116d46037214,0x71e146037214dad6,0x3d1d721f9d460372,0x141a603d1d821450,2]
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 193 [0xf62972973a0f299b,0xf1f9b09b459294a0,0x59292292a59622a3,0x931a592959294290,0x49a60f0ba78e3731,0x49751951a3494383,0x54a1a45854f1f495,0x549b60f130f4a7ee,0x948ee98e8a41a549,0x54b90f49230f4741,0x49781981a2a0f434,0xc60f80a8e11a3858,0x6a51ae90f8c90f49,0x575f1f575a0f571a,0xf371a58546496a0f,0x71a8a0f3494387a0,0x4aa0f71a58309a0f,0x5736f1f77a494315,0x9a0f7a7a0f375a0f,0xca0fba0f6497aa0f,0x97f1f6e964929629,0x596596e965964e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := decS stop_W 10 [0xd1d82a914603d1d8,0x35ad1d821460389,0x3721b7d460372146,0x4d146037214609ad,0x359721460e0d372a,0x2141a60359821450,2925214578072]
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 257 [0x1db51718a0f29521,0xa0f1291d915c8f1f,0xf171db1912916dbd,0x16136a0f613179f1,0xaaf1f292a6161616,0x2a192159292a9b42,0x92a9b5929ea0f629,0x9ee5fa0f19596592,0x35d60f430f794957,0x8545195fa0fbf1f5,0xe319438373493195,0xe119319e60f079b8,0x1f194987f60f80c8,0x44941958300b0fcf,0xaeed8e7941934547,0x39191b0f419530f4,0x93395393df1f3949,0xf2b0f71b0f0b0f3,0x49d727d17d65d23b,0x5b0f4b0f497491ad,0xbd21bd397b0f6b0f,0x1f09428b0f609392,0x90900952640919ef,0x962609679b0f09e,0x5a0961bd8b0f09e9,0x242123bd29209209,0xf219ff1f21925219,0x1bb0f27137d21ab0,0x923bdcb0f23bd12,157069944226]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := decS stop_W 12 [0x595a821460359898,0x214a1d5037214603,0x1ad37214503a3d7,0x4a72141950372145,0x7214503ec7214503,0x9145037214591d03,0x33a7214503db723,8517]
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 548 [0x5a3790102f002f5a,0x9eb0f7c1ddb0f171,0x915a05a526165a20,0x16147d675d215a40,0x5a092096eb0f2bd6,0xfb0f21924202f242,0x90920c0f4bd24bd7,0x922a0922a0924bd2,0xf1c0f08939a0920,0xe09e0302f897f92c,0x70f910fbee8ce59,0x99a3963901b39639,0x3907a39502f402f8,0x2f37602f89063960,0x2f7a902f802f370,0x899a899ab02f393a,0x9170f0a10f69e39a,0x897063933933963,0xfc02f741d3760739,0x39749f02fe02fd02,0xdd3dd7063c0f3737,0xc3cc1c0f32ed7cc4,0xfcc89112f9a012fc,0xed3412f312f89212,0xed3e43ed1ecc3cca,0xdeecee370b373764,0x70fa50fb30fa30f7,0xf4c0f32b0f890f2,0xf8c0f7c0f6c0f5c,0x12f612f512f70b9c,0xa12f912f812f69d7,0xf49c12f39b12f2ad,0xfac0f339e12fd12,0xfec0fdc0fcc0fbc,0x3978971d0f0d0ffc,0xff12f7ca370b70b7,0xc0f35dd739749022,0xe5bd35bdbed35bd2,0xe373774ee3e53ee1,0x3d0f2d0f3c30f7ee,0x7d0f6d0f5d0f4d0f,0xbd0fad0f9d0f8d0f,0xb339389dd0fcd0f,0x739349222f122f37,0x70f0779e37360f90,0xfd0fed0f33b0f673,0x33908930f90f906,0x522f37422f322f36,0x34b0f6190f40489e,0xf3393493dc3622f,0xf1e012d012d0640e,0x390890722f9a63e,0x2d012d922f822f89,0xf2d0f5c0f4c0f01,0xffee9ce99e19eed,0x2f570f470fd30fc1,0xc22fb22f769d07a2,0x5b0fba0f990f290f,0x22ddc22d00e0f3ca,0x50ca0302e0f1e0f3,0xf05e0f4e0f3e0f3,0xf22f39e22fd22f6e,0x232f132f032f490,0xf37332f339389339,0x90f9393493ca3432,0xd10fa9e6c0f360f,0xf36b0f6390f670f,0x89089039068e0f7e,0x702ad4532f074390,0x3943dc503ca22d0,0x32d032d39049449,0xf032d032d73e02e,0xeaceb9e29e3d0f7c,0x90f770f4e30f040f,0xd037b0fca0fa90f4,0xae0f9e0f7e0f322,0x404ce0fbe0f03]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := decS stop_W 14 [0x1450372145a2d037,0xd7214503b2d7a0d2,0x141a503721450390,0x5038972a91450372,0x50372145035a7214,0xc7ca2145037214fb,0x2145031b72145030,0x214503721c945037,107]
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 427 [0xe10fc9e37632f39,0x2f732f349339870f,0x7ade0f3933933983,0xe6d9e294d0f8c0f6,0xfb50ff30ff10f1f,0x1e0f3932f4974997,0x9329629639499e0f,0xb32fa32f7a394934,0xe32f7ad32f37c32f,0x70f0020fe9e3f32f,0xf39ee0f7a349349a,0x39497142f399a042,0x9c0f6342f242f393,0x120f2fe6f9e25d0f,0x4939b70fc50f040f,0x2649349ae0f2e0f3,0x8930f90f93933926,0x85d37fe0f3603390,0x3493531bd6fad404,0x53902020646bd339,0xac0f020f0f58959a,0x53ad078d57d56d0f,0x5dc0ca22921f0f57,0x237bd6bd52290dc,0xf0f4952f0f395229,0x374f0f3393893503,0xd360f90f93934935,0x2bd60bd4ad088d95,0x589506abd9bd8bd3,0x9535ca5075f0f539,0xfbc0f0202023954,0x904229240467d57d,0xf0f33924028bd522,0x3395ad098da5d376,0xabbd39358f0f7f0f,0x8d77d58d0fcc0f67,0xf497496adc9d79da,0xaf0fbe0f3e0f69f0,0xf7a39499bd5af0f5,0xf0f37df0fcf0fbf0,0xd0b8db5d37aff0fe,0xf39cbd7a7bd3497a,0xf39497101f59a001,0x9d0fdc0f6301f201,0x8add9d89dc8d87d5,0x395ce0f4e0f64939,0xec0f3c0f399a401f,0xdc5d254dfd0fad0f,0x43927501f39a7d97,0x3442f39439e9d99d,0xf398e0f5e0f4392,0x701f393601f395ee,0xbd3949cbd39abd24,0x5d29bd0ffc0f07ad,0x497499add8db7d0d,0x360542f49360801f,0x7a39dbd49549]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := decS stop_W 11 [0x45030b7214503aa7,0x3821e1e41a603821,0x9946037219941a60,0x972141a60302e821,0x1a6035a7211a6038,0xd8f1e2141a603824,0x1a60382141a603fa,174356]
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 298 [0x493642f497901f7a,0xd0f0d0f67a393495,0x9da9d4c7d6e5d29c,0x6de0f4946e0f649f,0xf39ebd7abbd29629,0x395393742f397a01,0xd2dd0f1d0f039493,0x4939aade8dd7d0f5,0xf00934bebd390390,0x6009190090f91b01,0x938cb01f4009009,0x30960943e9460090,0x43d01fc01f4e9fbd,0xce96dd8c0960946,0x8c8842f8c38cfed3,0x3e8c48c32e48942f,0xd43e950d30c84ef,0xc9b0fd90fe94e96,0x1f3e93750d3fe0f,0x1f011f34fbdf01fe,0x19a42f4e9760d411,0x19d42fc42f69b42f,0x94090e9311f211f4,0xd0141096e9430c4e,0x37943e943e9093c2,0x61fbd4873464411f,0xf632623620257409,0x1964609609679c01,0x6096696096096096,0x9364609411fd01f,0x1e01f511f04b059,0x261611f0e9040405,0x229711f03a346bd0,0x811f090640559043,9510752]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := decS stop_W 11 [0x1a60372a941a6037,0x8ca2141a60382a91,0x1a60382141a6031b,0x2141a6030b86b214,0x60fa72a91460c4d7,0xd3821460fa62a914,0x46035b82a91460e3,10897]
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 229 [0xf53a326253650202,0x9591f01f4853a11,0x9011f684b11f8480,0x593a3c11f6e95967,0x94be11f65965d11f,0x609f11f633a60960,0x1f650960964a111f,9559156508393761,0xf009121f05905909,0xa860090090401311,0x321f221f86fe5126,0xf521f5421f052291,0x1981a51985850421,0x1721f621f87fe512,0x42d821f542d05229,0xfd9a21f921f85850,0x3fe5f4e42d6a8b21,0xfd9590fc70f8220f,0x58511f0f0f42dab0,0x1f8d9d21f5d9c21f,0x12c17b0151621f22,0x17e21f1515151229,0x1f79031ff21f1515,0x1f129127157b0113,0x231f151515721f32,0xf431f331f151502c,103937329]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := decS stop_W 12 [0x14da0372146035b7,0x3897214da0362a9,0x82a916035a72a946,0x6030c82a914fb603,0x2a91c9460382a914,0x460382a914603aa8,0xa9ba1460372a9ba1,3121897526]
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 314 [0x15790d2c51918191,0xf69119e42f718717,0xcd1510cd1191f42,0xf90f18190d510cd1,0x51611f1f0f2cbb0f,0x31f8931f831f731f,0xf89fe51821f521fa,0xca052291231fe21,0xfc31fb31f8583101,0x3801d801de31fd31,0x3801d801d85301d8,0xafe3fae5152f052f,0xa0f690fd70f8420f,0xa3ca3cacb0fda0f0,0x535358352f252f3c,0x3538ca3041f8f31f,0x182ca41cd53a3261,0x29c21f0190848229,0x41f03a3731f2ba02,0xf020204921902021,0x1f279020d905c241,0x285c19023a7bd383,0xfe7d21d21f2192bc,0xf24931f28a141341,0x192441f842824f31,0xf842941541f48492,0x1f7d2918d985c641,0x94041f84a31f2979,0x21f21925c1929462,0x1ff21f2291bfe219,0x82ecb31f2ec22933,0x1f819852d2569282,0x31f52291cfe51a2,0x850ecc31f5ec431f,0xe515eec194952d85,0xfec19e70f8520f4f,1741744632560]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := decS stop_W 11 [0x34b72a9146034b8,0x898146034b6a9146,0x146ab0372146ab03,0x8982146012e38982,0x4603898aad214603,0x2146035a898287d1,0x35a897246035a897,8544]
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 280 [0x5c192829db229212,0x31f2791dfe212d92,0x282dbd31f2602295,0xd82db12921852d28,0xfe51b21f81a81952,0x741f05631f131f8e,0x1a85850741fe31f5,0xf8620f5fe525e49,0x1858911f3f0f49f7,0x2b313941f841f137,0x19181816135a1613,0xcd12cd1318119181,0x813170d31c82cd12,0x770d31cdb0f1a0f1,0x9452f19171871371,0x4f0f1c19552f6916,0xfc41fb41f3a41f13,0x7913131ce41f1d41,0x16132b3133af41f1,0x679841f86131315a,0x8652f61611be65a8,0xa69686f41f941f86,0x965a612be66c685,0x2902aa41f711f086,0x405064033a040402,0x9590548bd026140,0x3620253a11f53064,0x51f48b11f4803262,1083543936]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := decS stop_W 10 [0x1b898ca214603898,0x1c94603898214603,0x35a821460389aa82,0xc1d035a82146022e,0xa82146c1d0372146,0xb035a72146032e35,36608962601291]
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 297 [0x65f11f62679b41f6,0x39bd151f616c90c9,0xc41fd11f6064653a,0x33a65656c686264a,0xf85a56c90c965605,0x8598641f4848ad41,0x8d026d2186c485a,0x5abd45a841251f4,0x1f441f648605a424,0x6868679e41f86135,0x20219048646136d,0x2f2020202451f01b,0xf03c704020852f75,0x22920404041cd551,0x1903cd02a029020,0x403cd03cd0801908,0xb0f3a0f2a404052a,0x2f470704705703cf,0x3c190a52f6901995,0x4505051f1cd05f0f,0x4651f02a42a3c040,0x1f402a022902a040,0x57651f551f462d45,0x5420202851f751f4,0xdd62d42434522924,0x462d62e435343ed7,0xf43534394e04e62d,0xf4a0f790fd50f440,0x4343473dc0c0fea0,0xa51f951f45353435]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := decS stop_W 11 [0x35a842e2146035a8,0xfb6035a82152e460,0xa82146035a0c8214,0x35a0b86b2146035,0x372162d460372146,0x4603a1e7291e1460,0x3aa7ca14fb603721,1375072]
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 197 [0x1904751f0690202,0x51f0b52f02020202,0x2009009290424698,0x2905219241f033a0,0x202141f00902020,0x90209b19033a0202,0xf09951f069040095,0x21f090090090121,0x51f0490202059059,0xba3293ba1920202a,0xfc52f19180f840f,0xf293293ba372936f,0x19429e52f8294d52,0x62f19f52f8710291,0x819819483837f0f0,0x41934547162f419,0x192938f0f4194029,0x1f53a349bad0f8d3,0x1949561949c51fb5,0xd490900902901949,1671355]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := decS stop_W 15 [0x426d036214603eb7,0x15d72181d4603721,0x2146e5d037214603,0xe460372b1e146037,0xc7146031b0c721c1,0x146050d61c946030,0x1d0362146f2d0372,0x372d1e1460372145,0x41d14606214ead60,2]
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 302 [0x262f77957a0d491a,0x9491a479362f8794,0x9280fa40f79a0d57,0x1a151f5c11f9f0f4,0x50fb40f920f35349,0xa535349ca49380ff,0x47462f4ffe555e41,0x434194bf0f49060f,0x497562f8c51f1a45,0x49a20f80511a4058,0xf793235b1a58cf0f,0x937272349480fc40,0x3df0f49428798247,0x9662f8710211a232,0x84984948383ef0f4,0xf4947762f402041a,0x51f1949234354ff0,0xad009d319d51f53b,0x1a80194919491a3e,0x4959059190204919,0x1f19691901952cbd,0xf8b20f000f565ee5,0x11f001fe51f19580,0xfd40f4a654a1958e,0x2f76576f51f19680,0x51f1946962f86486,0xa62f3195656101ff,0xff40fc20f35b62f,0x2f373ca319780f16,0x5119535319d62fc6,0x1ff62f19e62f8710,0x7072f41958405820,0x9365301f41946564,0x5e061fd51f194541,0x19484100fbcebbe8,444770709079583]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := decS stop_W 13 [0xc1460372b9146037,0x6037214603bad72f,0x214603d2d76b1c94,0x3d10f721462e6037,0x7214620d03721460,0xc0e603721c7d4603,0x37146030baa7214,0xe10f460372146e2d,33]
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 295 [0x4200fcbe8a161f19,0x501f161f1948ae0d,0x2f3172f251f341f4,0x4195472f3372f527,0xf54cd198a47e0d,0x72f575260f050f43,0x5354601f54cd5195,0x9354519544cd672f,0x1943537772f31951,0x94701f319404dbe3,0xf494dbd494056d11,0x309491a361f84261,0xe11a718713150951,0x9801f4918400feb,0x900937872f31a091,0x1f1a380494083490,0x72f495497972f526,0x9090095491a4085a,0xfbe79491a5854954,0x37949479f0d4500f,0xd43c72f5795b72f,0x1f4901f49997797f,0x5491a6a51a351f54,0xf250f4d72f57600f,0x5449e72f53549360,0xe37f72f31a535449,0x943494353494040c,0x461f84194361f194,0xf1ce119ebd4066d1,0x55931561f1918700,0x561f197187135951,0x5661f1959159a01f,0x5351959059082f57,0x84019085661f182f,405]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := decS stop_W 1 [142928142391]
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 1060) (nx := stop_x_8) (decH stop_P_9 19 [0x195905937282f319,0x461f19380194083]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 382 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[66,97,185,17,85,266,96,101,79,0,149,75,72,73,45,92],[9,47,26,204,33,27,51,394,395,13,60,475,476,21,14,74],[591,592,610,611,77,3,4,6,7,412,415,436,439,12,298,299],[300,2,305,306,307,314,315,316,317,318,320,321,322,324,332,333],[334,335,336,337,5,338,339,340,341,342,343,345,346,347,355,356],[357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372],[373,374,375,376,377,16,380,381,382,383,384,385,386,387,388,389],[396,397,398,399,400,401,404,405,406,407,408,409,418,419,420,421],[40,425,426,427,428,429,430,431,432,433,434,444,445,446,447,448],[449,450,451,452,453,454,455,456,457,458,459,8,465,466,467,468],[469,470,471,472,473,474,477,478,479,480,481,486,487,488,489,490],[491,496,497,498,499,500,501,502,503,504,505,513,514,515,516,517],[518,519,520,521,522,523,529,530,531,532,533,534,535,536,537,538],[547,548,549,550,551,10,556,557,558,559,560,575,576,577,578,579],[580,581,582,583,584,585,586,595,596,597,598,599,600,601,612,613],[614,615,627,628,629,630,631,632,633,642,643,644,645,76,649,650],[658,659,11,669,676,301,302,303,304,308,309,310,311,312,313,319],[323,325,326,327,328,329,330,331,344,348,349,350,351,352,353,354],[378,379,390,391,392,393,402,403,410,411,413,414,416,417,422,423],[424,435,437,438,440,441,442,443,460,461,462,463,464,482,483,484],[485,492,493,494,495,506,507,508,509,510,511,512,524,525,526,527],[528,539,540,541,542,543,544,545,546,552,553,554,555,24,561,562],[563,564,565,566,567,568,569,570,571,572,573,574,587,588,589,590],[593,594,602,603,604,605,606,607,608,609,616,617,618,619,620,621],[622,623,624,625,626,634,635,636,637,638,639,640,641,646,647,648],[651,652,653,654,655,656,657,660,661,662,663,664,665,666,667,668],[670,671,672,673,674,675,677,678,679]]
def stop_d_10_0 : List (List Nat) := decS stop_W 13 [0x603e4d72146cb037,0xd72170d46037214,0x28a146037214603d,0x14603721460300d7,0x2c372146036c75c2,0x7b72174603721460,0x7214603097214603,558237331]
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 382) (nx := stop_x_9) (decH stop_P_10 493 [0x1917b26b5b109309,0xfbdebddbdcbd38b0,0x190bb2ab9b8b080,0xcd2cd1cd0cd13019,0x910915cd014cd83,0x190190eb2dbcb13,0x6cd3130c7fbca309,0xcd33cca01902c21c,0x8cd30190724c0ca7,0xda1acd30190809cd,0xd030dcd8ccdbcd30,0xc5c6da09309309ec,0x269cda01908c27c6,0xbc093090190196ac,0x310d200dfcecdccc,0xd20dbc0190fcd31,0x1901dd0dd340d23,0xdd33dd432dd03019,0x90806dd5dd3ea14,0xd60d50dea093093,0x90dea019052580d7,0x303030190190525,0xe0dd0dc0db0da0d4,0xd211d01d4040f0d2,0x8080fa1080404021,0xd51d41d31dfa8080,0xd91dfa081d271d61,0xdfb6101310b1d2a1,0x1da0d50dccc1d6c1,0xd10148dd7dd15913,0xd12d02df1d6e1dd1,0xb162d52d42d32d22,0x9dd695c769d91695,0xcddbdd3add693709,0x1d141db0d60ddc69,0xd72d1f959e9f9e9d,0xc2db2dd9a2d92d82,0x2de2d7d2d1eddddd,0xedfdd23d13d03df,0x4703ed1b2ed1ed0b,0x3d53d43d33d074ed,0xd1d95ed129101316,0xd6c773d10147ed6e,0x3d151dc0d70dec73,0x3dc3db3d7a3d93d8,0xd0614d04df3de3dd,0x159d9f9e90a3638e,0xedbed3baed9ed2b6,0xa6b10eed464ded0c,0xdfc0a60a0c65910,0xd83df9e9161dd0d8,0x64d5954d44d34d24,0xb4da4d94d84d674d,0xd05df4de4dd4dc4d,0xd7c1c25d1013115,0xd129171de0d25d50,0x793fd2fd1fd0fdfe,0xd55d545d35d10141,0x5da5d95d85d75d65,50651]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := decS stop_W 14 [0x46032b7229146037,0x40d372146038721,0x1d7f921460372146,0x214603597214603d,0x2141a60372145036,0x46038972a9146037,0xb60372146035a721,0xca2146037214f]
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 382) (nx := stop_x_9) (decH stop_P_10 614 [0x3202892891a18921,0x4d72d12892893202,0xd13a792a3a2a35d2,0x6d206df5d1ae5dd5,0xfd6fd3b0b5fd4fd1,0x6d156d46d36d26d7,0x29fd4208fd76d26,0x1411abfdafd10131,0xd124a24a24a24a10,0xdc6db6d2a6d96d86,0x517d07df6de6dd6,0x791a3a2a5a353cfd,0xeffd1befddfd2b5,0xb1020e45410e0510,0x510d8c2c5a7915a7,0xa34d82d181df0d5a,0x7d7937d27d86d3a2,0x7d87d77d67d57d54,0x930e0c7db7da7d9,0x1070e60e50e40e10,0x8d08df7de7dd7d10,0x27dd5d44d92d1801,0xd58d48d38d28d404,0x18b0ea0e90e80e68,0xd418f0ee0ed0ec0e,0x40b8da8d98d88d78,0x31e21e11e01e0c8d,73040445047677649,0xd09df8de8dd8dc8d,0x61e51ecb9b41e019,0x91d01d90d20d9c3c,0xde1da1e91e81e71e,0x5d74d64d93dc2db2,0x28dd7d47d96df5d4,0x1ec1eb1e29d8d78d,0x22e12e02ef1ee1ed,0xd69d59d49d39d29d,0x9db9da9d99d89d79,0x32e065dbab99d9dc,0x930d56994c635993,0x2e156aa1d11d9959,0xa3dd2d2b662e52e4,0x88d38de7da6d06d5,0x8a5397a629d6ae8d,0x9d082e45472e0549,0xad68a57a60adf9de,0xa92a94ad3ad52ad1,0x7370992e027a9292,0x92a92a9b2ea2e320,0x5d94d84de2d7f1d2,0xd2e10b71c2e57d25,0x9f8d98d48df7de2e,0xf9de9d03ef2e39d2,0x5adaa49aa79a20ad,0x8ad27ad9a3926ad7,0xe43e4733e023e13e,0x6023632060763e53,0x39193e3b683e73e1,0x4a3e06299a26a7a6,0x26392b92b90b3e46,0xdf2d6392b92b92b9,0xd67d265da4db3d03,0x49d3909da8d58d08,0x6badaad9ad9a27a6,0xe05fad2eaddadcad,0x5e3ed3e15c9353c3,0xa714e04e491f3e1b,0x45424e056a8a529a,0x7c9495ebbbc9034e,0x1d21dc95c940d5ac,0x6d16d5b4d702d49b,0xd4919db8d68d18db,0xadaad9adaa78a559,0xd03bd2bd51bd0bdb,0xdc3d13d60144e04b,0xd4bd077dc6d26d75,0xd5ad664e54e04069,0xd712d486bd5bd00b,0x1487dd6d36d85dc4,0x71ad2984e79d74e4,0xa4e94e805bd4cad]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := decS stop_W 6 [0x46031b72146030c7,0x4603721c94603721,0xb7214603aa76b21,2180611]
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 382) (nx := stop_x_9) (decH stop_P_10 155 [0x64d4ec4e8041b4e8,0xde6d46d95dd3d23d,0xbd81bd6ad689d497,0xa1f4e009e4e08bd7,0x25e15e04005eba0b,0xd56da5dd4d722dba,0xd72ad99dba0a7df6,0xd9bd00935e7bd0da,0x145e0e4de3d33d32,0xa9d9bd007d66d50,0xbd0ead7ad565e55e,0x3d43d42d48abd048,0x5e414b7d2b5df4df,0xe85e42bd23adb9d7,0xeb5e41a5e80abd95,0x5d04d53d52d480c5,0x8ad5c9d417d76d50,0xb1d5e0bbd6bd8fad,0xd62d4b04f5ee5e04,0xc7d2c5d15d14d63,0xbbd03bd24add9d4b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 33 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,1,298,299,75,300,301,302,303,304,305,306,307,308,309,310],[311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326],[327,328,329,330]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [34889782]
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 33) (nx := stop_x_10) (decH stop_P_11 38 [0x9119098765014320,0x9998979695949392,0xa1a0af9e9d9c9b9a,0xa9a8a7a6a5a4a3a2,10]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18216181103871868979
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.not, [0]⟩, ⟨.or, [7,5]⟩, ⟨.or, [1,3]⟩, ⟨.and, [1,4]⟩, ⟨.or, [6,4]⟩, ⟨.and, [8,11]⟩, ⟨.and, [2,3]⟩, ⟨.or, [10,13]⟩, ⟨.and, [14,12]⟩, ⟨.and, [4,5]⟩, ⟨.or, [9,16]⟩, ⟨.not, [17]⟩, ⟨.or, [15,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127910__k14

theorem PEqualNP.Outside.V_meta_127910__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127910__k14.upper, PEqualNP.Outside.V_meta_127910__k14.lower⟩
