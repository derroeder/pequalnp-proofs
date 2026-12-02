import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127253__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def aY (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem aX {u d} (h : aY u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : aY u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases aX h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : aY u d) : aY u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases aX h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def be (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), aY u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ be u target k (insert (bin d a b) U)
theorem be.stop {u} {target : Sig} (hp : proper target) : be u target 0 {target} := ⟨rfl, hp⟩
theorem be.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : aY u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : be u target k (insert (bin d a b) U)) :
    be u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem be.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), be u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (be.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : aY u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : be u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (be.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : be u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : be u target k S) : ∀ a ∈ S, proper a := by
  induction h using be.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma cX {u target k S} (h : be u target k S) : S.card ≤ k + 1 := by
  induction h using be.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bx (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bP (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma cN (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma cj (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bt {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, cN, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, cN, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def cp (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem ck (i) (d : Bool) (a b : Sig) : bit i (cp d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [cp, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [cp, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (cp d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bt
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ck, ha, hb, cj, cN, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (cp false) one
  | .or => xs.foldr (cp true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def c9 (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bt <;> intro i <;>
    simp only [cj, bx, bP, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma db {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, aY u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : aY u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases aX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases db ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases aX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases db hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases aX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bP] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : c9 u w a) (hb : c9 u w b) :
    c9 u w (cp d a b) ∨ witness u w (nrm u (cp d a b)) := by
  cases u
  · have e : cp d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold c9
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold c9
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem cm {u w} {v : Sig} (h : v = zero ∨ v = one) : c9 u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : c9 u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact cm (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : c9 true w a) : c9 true w (neg a) := by
  unfold c9
  rwa [nrm_neg]
def aZ (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → aZ g = false) :
    c9 u (w.map (nrm u)) (gv w g) ∨ (aZ g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : c9 u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (cp d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (cp d) (if d then zero else one))) := by
    have unit (v : Sig) : cp d v (if d then zero else one) = v := by
      apply bt
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ck, bP, Bool.and_true]; simp only [ite_true, ck, bx, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (cm (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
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
    | nil => exact cm (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : be u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ be u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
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
        have ht : be u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, be.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, aZ g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !aZ g) ∧ be u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, be.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if aZ g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : aZ g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bx _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bP _
    | cons a l ih =>
      change bit i (cp false _ _) = (_ && _)
      rw [ck]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bx _
    | cons a l ih =>
      change bit i (cp true _ _) = (_ || _)
      rw [ck]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [cN, bx]
    | cons a l => exact cN _ _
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
abbrev aM (R : Type) := R → Bool
def inv {R} (a : aM R) : aM R := fun r => !(a r)
def aV {R} (isOr : Bool) (a b : aM R) : aM R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : aM R) : aM R :=
  if d = 0 then aV false a b else if d = 1 then aV true a b else
    if d = 2 then aV false a (inv b) else aV false (inv a) b
def aB {R} (a : aM R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : aM R) : Nat := by
  classical exact if aB a then 1 else 0
noncomputable def mass {R} (xs : List (aM R)) : Nat := (xs.map cost).sum
def af {R} (u : Bool) (pool : List (aM R)) (v : aM R) : Prop :=
  v ∈ pool ∨ aB v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (aM R)) := ∀ a ∈ xs, af u pool a
def aQ {R} (u : Bool) (roots : List (aM R)) : Nat → List (aM R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (aM R)) (a b : aM R), aQ u roots p bank ∧ af u bank a ∧
      af u bank b ∧ c = aV op a b :: bank
theorem aQ.start {R u} {roots : List (aM R)} : aQ u roots 0 roots := rfl
theorem aQ.two {R u} {roots : List (aM R)} {p bank a b} (op : Bool) (h : aQ u roots p bank)
    (ha : af u bank a) (hb : af u bank b) : aQ u roots (p + 1) (aV op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem aQ.ind {R u} {roots : List (aM R)} {motive : ∀ p bank, aQ u roots p bank → Prop}
    (start : motive 0 roots aQ.start)
    (two : ∀ {p bank a b} (op : Bool) (h : aQ u roots p bank) (ha : af u bank a)
      (hb : af u bank b), motive p bank h →
      motive (p + 1) (aV op a b :: bank) (aQ.two op h ha hb))
    {p bank} (h : aQ u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : aM R) : Nat → List (aM R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : aM R) (rest : List (aM R)), aY u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : aM R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : aM R} {s : Nat} {xs zs : List (aM R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : aM R} {s : Nat} {a b : aM R} {rest : List (aM R)} (op : Nat) (hd : aY u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : aM R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : aY u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cH {R} (a : aM R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : aM R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem ch {R} {a : aM R} (h : aB a) : aB (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem cU {R} (a : aM R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : aM R) : cost (inv a) = cost a := by
  have : aB (inv a) ↔ aB a := ⟨fun h => cU a ▸ ch h, ch⟩
  by_cases h : aB a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬aB (inv a) from fun x => h (this.mp x), ite_false]
theorem c6 {R u} {bank : List (aM R)} {a} (hu : u = true) (h : af u bank a) : af u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (cU a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (ch h))
  · exact Or.inl h
theorem both_constant {R} {a b : aM R} (op) (h : aB a) (g : aB b) : aB (aV op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : aM R} {bank}
    (h : aB a ∨ aB b) (ha : af u bank a) (hb : af u bank b) : af u bank (aV op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [aV, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [aV, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [aV, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [aV, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [aV, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [aV, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [aV, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [aV, ite_true, Bool.or_true]⟩)
theorem bQ {R u} {bank v} (w : aM R) (h : af u bank v) : af u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (aM R)) {p bank a b} (op) (hp : aQ u roots p bank)
    (ha : af u bank a) (hb : af u bank b) :
    ∃ q next, aQ u roots q next ∧ af u next (aV op a b) ∧
      (∀ v, af u bank v → af u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (aV op a b) := by
  classical
  by_cases c : aB a ∨ aB b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : aB a <;> by_cases cb : aB b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬aB a := fun h => c (Or.inl h)
    have cb : ¬aB b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, aQ.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => bQ _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (aM R)} {d a b} (hd : aY u d) (ha : af u bank a) (hb : af u bank b) :
    ∃ op x y, comb d a b = aV op x y ∧ af u bank x ∧ af u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases aX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, c6 hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, c6 hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (aM R)) {p bank a b} (d) (hd : aY u d) (hp : aQ u roots p bank)
    (ha : af u bank a) (hb : af u bank b) :
    ∃ q next, aQ u roots q next ∧ af u next (comb d a b) ∧
      (∀ v, af u bank v → af u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : aM R} (nc : ¬aB goal) {s ws}
    (h : Run u goal s ws) (roots : List (aM R)) {p bank}
    (hp : aQ u roots p bank) (hs : supply u bank ws) :
    ∃ q next, aQ u roots q next ∧ af u next goal ∧ q + mass ws ≤ p + s := by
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
    rw [cH] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [cH, cH]
    omega
def observe (a : Sig) : aM Row := fun r => bit r a
def table (f : aM Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bK (f : aM Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem cC (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bK (observe v) ⟨j, hj⟩
theorem observe_table (f : aM Row) : observe (table f) = f := by funext r; exact bK f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact cN _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, cj, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem cY {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma cw (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : be u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using be.ind generalizing v with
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
    have bm := cY kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := cY ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact cw a b U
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
theorem table_inv (f : aM Row) : table (inv f) = neg (table f) := by
  rw [← cC (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : aM Row) : table (aV d f g) = cp d (table f) (table g) := by
  apply bt; intro r; rw [bK, ck, bK, bK]; cases d <;> rfl
theorem cE {u} {bank : List (aM Row)} {a} (h : af u bank a) :
    c9 u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply cm
    cases b
    · exact Or.inl (bt fun i => (bK _ i).trans (bx i).symm)
    · exact Or.inr (bt fun i => (bK _ i).trans (bP i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (aM Row)} {p bank}
    (h : aQ u roots p bank) {T k S} (run : be u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ be u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using aQ.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (cE ha) (cE hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def bg (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all bg = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [bg, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : bg T = true) (nR : roots.all bg = true)
    (h : aQ u (roots.map observe) p bank) (hit : af u bank (observe T)) :
    ∃ k S, k ≤ p ∧ be u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := cE hit
  rw [cC] at hm
  unfold c9 at hm
  rw [nrm_id (by simp only [bg, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (be.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, cC, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem cd {u T k S} (h : be u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using be.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [cj, cj, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : be u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := cd h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem c7 {u T k S} (h : be u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using be.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [cj] at hp hn
      subst none
      rcases aX hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
  ∀ p bank, aQ u (roots.map observe) p bank → af u bank (observe T) → L ≤ p
def aw (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬be u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : bg T = true) (nR : roots.all bg = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : aw u T L roots.toFinset) : Lower u roots T (L + 1) := by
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
theorem cq {v : Sig} (hv : proper v) : ¬aB (observe v) := by
  rintro ⟨b, h⟩
  have hr : c9 false [] v := by
    apply cm
    cases b
    · exact Or.inl (bt fun i => (congrFun h i).trans (bx i).symm)
    · exact Or.inr (bt fun i => (congrFun h i).trans (bP i).symm)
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
theorem aG (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem aF (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem bp (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem cQ (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem ct (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [aF, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [aF, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bt; intro r; rw [cj, aG, aG, aG]
  by_cases h0 : o = 0
  · subst h0; exact aF a b _
  by_cases h1 : o = 1
  · subst h1; exact bp a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cQ, aF]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [cQ, aF]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, aY u e ∧ ∀ a b, bin o a b = bin e a b := by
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
  apply bt; intro r; rw [aG, bP]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def bB (R : List Nat) : List Sig := R.map fun i => W (xN i)
def bV (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (bB R) (W T) L
def aC (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bB R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ bg (W T) = true ∧ (bB R).Nodup ∧ (bB R).all bg = true ∧
  (∀ a ∈ bB R, Essential (W T) (bB R) a) ∧ proper (W T)
theorem bU {T R E} (h : aC T R E = true) : BaseP T R := by
  simp only [aC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ bB R, Essential (W T) (bB R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [aG, aG]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [aG, aG]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (aG 0 T).trans h0; simp only [bg, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (aG 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [bg, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bx, bx] at hd; exact hd rfl
      · intro hh; rw [hh, bP, bP] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : aC T R E = true) (h : aw u (W T) K (bB R).toFinset) :
    bV u R T (K + 1) := by
  have b := bU hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : aC T R E = true) (h : K + 2 ≤ R.length) : bV u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := bU hB
  have := cX run
  rw [List.toFinset_card_of_nodup b.2.2.1, bB, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def bw (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, aY u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (bw ws a b d ka kb).length ≤ cap →
      aw u T (cap - 1) (bw ws a b d ka kb).toFinset) :
    aw u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using be.ind with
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
      exact cw a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := cY kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (bw ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, cY ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (bw ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := cX tail
    have len : (bw ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def bT (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def bq (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem de (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bq rest a b z ka kb).map W).toFinset = (bT rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [bq, bT, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (bq rest a b z ka kb).length = (bT rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [bq, bT, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ bq rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [bq, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (bT rest a b z ka kb).Nodup) :
    ((bq rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((bq rest a b z ka kb).map W).toFinset.card = (bT rest a b z ka kb).length := by
    rw [de, List.toFinset_card_of_nodup nk]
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
def ae (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, aw u (W T) k (s.map W).toFinset
theorem aD (u T k) : ae u T k [] := fun _ h => by cases h
theorem ad {u T k D1 D2} (h1 : ae u T k D1) (h2 : ae u T k D2) : ae u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bH {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem aJ {u R T E K W'} (hB : aC T R E = true) (hI : ae u T K W')
    (h : W'.contains (R.map xN) = true) : bV u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [bB, List.map_map, Function.comp_def] using this
def ah {R S : Type} (rows : S → R) (a : aM R) : aM S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : aM R) (ws) :
    (kept k a ws).map (ah rows) = kept k (ah rows a) (ws.map (ah rows)) := by cases k <;> rfl
theorem da {R S : Type} (rows : S → R) (d) (a b : aM R) :
    ah rows (comb d a b) = comb d (ah rows a) (ah rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (ah rows goal) s (ws.map (ah rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, da] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬aB (ah rows goal)) {roots : List (aM S)} {p bank L}
    (hp : aQ u roots p bank) (hs : supply u bank (ws.map (ah rows)))
    (hl : ∀ q bs, aQ u roots q bs → af u bs (ah rows goal) → L ≤ q) :
    L + mass (ws.map (ah rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev bd := Nat × Nat × List Nat × Bool
def ac (u : Bool) (R : List Nat) (T : Nat) (s : bd) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bB R, af u (roots.map observe) (ah f (observe a))) ∧
    ¬aB (ah f (observe (W T))) ∧
    ∀ p bank, aQ u (roots.map observe) p bank → af u bank (ah f (observe (W T))) → s.2.1 ≤ p) ∧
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
theorem dc (v i : Nat) (b : Bool) :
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
theorem cG (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, bp, dc, decide_eq_false hne, Bool.and_false, Bool.or_false]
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
      rw [cG vs _ _ v hv_not, bp, dc, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [bp, dc, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem ak {u R T E R' E' G d L vs w flip} (_hB : aC T R E = true) (hB' : aC G R' E' = true)
    (hL : bV u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : ac u R T (d, L, vs, flip) := by
  have b' := bU hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := aG _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ bB R, af u ((bB R').map observe) (ah f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : ah f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, aG, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : ah f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact cG vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, bB R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : ah f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact cq b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : ah f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => cq b'.2.2.2.2.2 (by rw [← cU (observe (W G))]; exact ch hc)
  · cases flip
    · have obs : ah f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, aG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : ah f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, aG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := c6 hu ha
      rw [cU] at ha'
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
abbrev RF (f : Row → Row) (v : Nat) : aM Row := ah f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (aM Row)) (P : List Nat) : Prop := ∀ v ∈ P, af u bank (RF f v)
theorem cR (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := aG _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [aG] at h; rw [cR, cR]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [cR]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [aG] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [cR, cR]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : aB (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : af u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := c6 hu e; rwa [cU] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : aQ u roots p bank) (hP : PS u f bank P)
    (ha : af u bank (RF f a)) (hb : af u bank (RF f b)) :
    ∃ next, aQ u roots (p + 1) next ∧ PS u f next P ∧ af u next (RF f (nb o a b)) ∧ ∀ v, af u bank v → af u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, da]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, aQ.two op hr hx hy, fun v hv => bQ _ (hP v hv), ?_, fun v hv => bQ _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : af u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : aQ u roots p bank)
    (hP : PS u f bank P) : ∃ next, aQ u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, aQ u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, aQ.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => bQ _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev bv := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def bX (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then bX u d P vs (Nat.add acc 1)
    else if avD u d P m then bX u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cZ (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bv) : Bool :=
  match bX u c.1 c.2.2.2 rest 0 with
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
theorem dg {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    af u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem df {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), bX u d P l acc = some s0 →
      (∀ v ∈ l, af u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [bX, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold bX at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := df dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact dg dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := df dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact dg dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, cH]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (aM Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((bT rest a b z ka kb).map observe).map (ah f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [bT, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : bv) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (aM Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬aB (ah f (observe (W T))) ∧ aQ u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, aQ u (roots.map observe) p bank → af u bank (ah f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (bT rest a b (nb o a b) ka kb).Nodup)
    (h : cZ u k rest a b (nb o a b) ka kb c = true) :
    aw u (W T) k (bT rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cZ at h
  cases hr0 : bX u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := df dom hP rest 0 s0 hr0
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
    have key : ∃ q bank', aQ u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ af u bank' (RF f (nb o a b)) ∧
        (∀ v, af u bank v → af u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (dg dom hP ha') (dg dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, dg dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((bT rest a b (nb o a b) ka kb).map observe).map (ah f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), af u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact dg dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact dg dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, cH] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def bJ (u : Bool) (Z : List bd) (c : Nat × List (Nat × Nat × Nat)) : bv :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem aT {u R T} {Z : List bd} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, ac u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bJ u Z), CutP u R T c := by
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
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (aQ.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [bJ, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bz (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bK _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bt; intro r; simp only [bz, cj]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bz, bz, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bz f zero ⟨j, hj⟩).trans ((bx _).trans (bx ⟨j, hj⟩).symm)
  · exact (bz f one ⟨j, hj⟩).trans ((bP _).trans (bP ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : be u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    be u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using be.ind with
  | stop hp => simp only [Finset.image_singleton]; exact be.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact be.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
def cF (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem dd : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (cF i v) = rename (sig i) (W v) := by
  apply bt; intro r; rw [aG, bz, aG]
  have e : (cF i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold cF; rw [bp, bp, s1, s2, aF, aF, aF]
  rw [e]
  rcases (dd ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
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
def bZ (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => cF i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (bZ l a) = W (bZ l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (cF i a) = W (cF i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bt; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bz, bz, (dd ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (bZ l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : aw u (W T) k ((s.map (bZ l)).map W).toFinset) : aw u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : aw u (W (bZ l T)) k ((s.map (bZ l)).map W).toFinset),
      aw u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (bZ [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : aw u (W (cF i T)) k ((s.map (cF i)).map W).toFinset := by
        apply ih hl' (cF i T) (s.map (cF i))
        have e1 : (s.map (cF i)).map (bZ l) = s.map (bZ (i :: l)) := by rw [List.map_map]; rfl
        have e2 : bZ l (cF i T) = bZ (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (dd ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (cF i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev bn (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def bn.owns {S T} (H : bn S T) : Sig → Row → Row → Prop := H.1
theorem bn.total {S T} (H : bn S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem bn.valid {S T} (H : bn S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem bn.unique {S T} (H : bn S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem bn.rect {S T} (H : bn S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (bn {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : bn (insert (bin d a b) U) T) : Nonempty (bn (insert a (insert b U)) T) := by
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
      rw [cj] at hp hn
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
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : be false T k S) (tight : S.card = k + 1) :
    Nonempty (bn S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := cX tail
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
def aP (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def bF (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then bF m1 e1 m2 e2 w ws
      else if Nat.beq a w then bF m1 e1 m2 e2 a ws
      else (false, 0)
    else bF m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := bF q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := bF q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : bn ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [aG]; exact tp) (by rw [aG]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [aG] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem cf (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem cK {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem cg (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aF, hwp, Bool.false_and, cf] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [aF, hwp, Bool.false_and, cf] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [aF, bp]
      by_cases hip : i = p
      · subst hip; rw [hwp, cf]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, cK hip]; rfl
        · rw [cK hip, cK hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [aF, bp, hwq, cf, Bool.or_true, Bool.true_and, cK hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (bF m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (bF m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (bF m1 e1 m2 e2 a ws).2) ∧
    ((bF m1 e1 m2 e2 a ws).2 = 0 ∨ (bF m1 e1 m2 e2 a ws).2 = a ∨ (bF m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold bF at h ⊢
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
        have hrw : (bF m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem cv {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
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
    (hT : kwOK T q = true) (h : kwFast l (aP q) = true) : aw false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := cX run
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
  unfold kwFast aP at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (cg q.1) (cg q.2.2.2.1) l 0 hr1
  have ho1 := cv hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := cv hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (bF (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (cg q.1) (cg q.2.2.2.2.2) l 0 hr2
    have ho3 := cv hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := cv hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (bF (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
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
    rw [aG, aG] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem c8 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
  have hadd := c8 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cu {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bY (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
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
  rw [aF, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [bY, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem cc {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def bk (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (bk N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (bk N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [bk, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + bk N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (bk N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * bk N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + bk N m * x * 2 ^ N < 2 ^ N + bk N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = bk N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * bk N m + 1) * 2 ^ N := by rw [Nat.mul_comm (bk N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (bk N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (bk N (m + 1)) = 2 ^ N * Nat.mul x (bk N m) + x := by
      change x * (1 + bk N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (bk N m)]
      rw [Nat.mul_comm (bk N m) x, Nat.mul_comm (x * bk N m) (2 ^ N)]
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
def bM (bu aU : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then bu else 0) (Nat.mul (bM bu aU w ms) aU)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, bM, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, bM, List.length_cons, Nat.succ_mul, ct]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, bM, bp, ct]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def aN (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (aN w ms) 2)
theorem cT (w : Nat) : ∀ Q : List Nat, aN w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, aN, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := cT w qs
    simp only [List.map_cons, aN, List.length_cons, Nat.pow_succ, ct]
    change ((bif w.testBit q then 1 else 0) ||| (aN w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (aN w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, aN, bp, ct]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (aN w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (aN w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aN w (qs.map (Nat.pow 2)) * 2 = aN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (aN w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aN w (qs.map (Nat.pow 2)) * 2 = aN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
    aw uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := cc hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := c7 run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aG]; exact hpi.2) (by rw [aG]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aG] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := cd run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [aG, aG, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [aG, aG]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def ag (l : List α) : List (List α) := grp16 16 [] l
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
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ ag l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def cA (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : cA (ag l) i = some x) : x ∈ l := by
  unfold cA at h
  cases hb : nth (ag l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev bA := List bv × List KwD × List (List Nat) × List Nat × List Nat
def bA.cuts (t : bA) : List bv := t.1
def bA.kws (t : bA) : List KwD := t.2.1
def bA.perms (t : bA) : List (List Nat) := t.2.2.1
def bA.mts (t : bA) : List Nat := t.2.2.2.1
def bA.xts (t : bA) : List Nat := t.2.2.2.2
def bG (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match cA cuts i with
    | some c => cZ u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match cA aj (Nat.sub i n0) with
      | some q => kwFast (bq rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), cA nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := bq rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (bZ l w) s))
    | _, _ => false
def aW : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match aW ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def ce (u : Bool) (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab au : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add ay (Nat.add (bl ka) (bl kb))) || !(Nat.beq m an) then some hs
  else match hs with
    | p :: hs' => if bG u k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if bG u k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
    | [] => none
def aK (u : Bool) (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aq kz : Nat) (ab au hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor aq kz
  match ce u an k ay n0 n1 nl cuts aj perms nx ab au a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match ce u an k ay n0 n1 nl cuts aj perms nx ab au a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match ce u an k ay n0 n1 nl cuts aj perms nx ab au a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  ce u an k ay n0 n1 nl cuts aj perms nx ab au a b z false false m0 hs3
def bh (u : Bool) (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aq : Nat) (ab au hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aK true an k ay n0 n1 nl cuts aj perms nx a b z0 kaM kbM aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab au hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else aK true an k ay n0 n1 nl cuts aj perms nx a b z1 kaM kbM aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab au hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else aK true an k ay n0 n1 nl cuts aj perms nx a b z2 kaM kbM aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab au hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else aK true an k ay n0 n1 nl cuts aj perms nx a b z3 kaM kbM aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ab au hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else aK false an k ay n0 n1 nl cuts aj perms nx a b z0 kaM kbM aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ab au hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else aK false an k ay n0 n1 nl cuts aj perms nx a b z1 kaM kbM aq (Nat.land (Nat.lor ua ub) (Nat.land va vb)) ab au hs1
def goBK (u : Bool) (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (ab : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: au, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let aq := Nat.lor prefK sfAfter
    match bh u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM aq ab au hs with
    | none => none
    | some hs' => goBK u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM (b :: ab) bs au sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (ab : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM ab as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u an k ay n0 n1 nl cuts aj perms nx s (a :: ab) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (bu aU bC an : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := bM bu aU w PM
  let vw := Nat.mul (aN w QM) bC
  let vw' := bif u then vw else Nat.sub an vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u bu aU bC an PM QM)
    goAK u an k (s.length - 2) n0 n1 nl cuts aj perms nx s [] winfo s (aW winfo) 0 hs
def bR (u : Bool) (T k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs with
    | none => false
    | some hs' => bR u T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx ss hs'
abbrev bj (u : Bool) (R : List Nat) (T : Nat) (t : bA) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : bA) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem bc {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : bj u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : bj u R T t)
    (hn : ∀ s ∈ next, aw u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bT rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bq rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : bG u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) rest a b (nb o a b) ja jb i = true) :
    aw u (W T) k (bT rest a b (nb o a b) ja jb).toFinset := by
  unfold bG at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : cA (ag next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ bq rest a b (nb o a b) ja jb, mem1 (bZ l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← de]
          apply perm_sound l hsym
          have hsub : (((bq rest a b (nb o a b) ja jb).map (bZ l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((bq rest a b (nb o a b) ja jb).map (bZ l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (bZ l)).map W).Nodup := by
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
          have hcard : (s.map W).toFinset.card ≤ (((bq rest a b (nb o a b) ja jb).map (bZ l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : cA (ag (t.kws.map aP)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← de]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (bq rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [bT, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : cA (ag t.cuts) i with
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
def aE (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : aE u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem ba {u P Q m1 m2 l1 l2} (h1 : aE u P Q m1 l1) (h2 : aE u P Q m2 l2) :
    aE u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [bp, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bN {u P Q x} (hx : WInv u P Q x) : aE u P Q x.2.2.2 [x.1] := by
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
    let vw := Nat.mul (aN w (Q.map (Nat.pow 2))) (bk Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, bM (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bM (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bM (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := bM (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (aN w (Q.map (Nat.pow 2))) (bk N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (aN w (Q.map (Nat.pow 2))) (cT w Q)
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
    rw [mul_mkRep_tb N M (aN w (Q.map (Nat.pow 2))) (cT w Q) i j hi hj, packVraw_tb w Q j hj]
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
    rw [Bool.cond_false, aF, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, cQ, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    aE u P Q ((aW ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := bN (hxs x (List.mem_cons_self ..))
    unfold aW
    cases hs : aW xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [bp, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ba hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ba hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aE u P Q kz [z] := by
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
    aE u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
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
  · rw [aF, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [cQ, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem bD (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (bT rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [bT, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bA} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {ab au hs hs' : List Nat} {extra : List Nat}
    (ht : bj u R T0 t) (hn : ∀ sx ∈ next, aw u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (bT (ab ++ au) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bq (ab ++ au) a b (nb o a b) ja jb, x < 2 ^ 64)
    (cW : s.length - 2 = (ab ++ au).length) (hfit : (ab ++ au).length + (bl ja + bl jb) ≤ k)
    (hmc : aE u t.mts t.xts m ((ab ++ au) ++ extra))
    (hefin : (((ab ++ au) ++ extra).map W).toFinset = (bT (ab ++ au) a b (nb o a b) ja jb).toFinset)
    (hbr : ce u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
      ab au a b (nb o a b) ja jb m hs = some hs') :
    aw u (W T0) k (bT (ab ++ au) a b (nb o a b) ja jb).toFinset := by
  unfold ce at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : bG u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) (ab ++ au) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : bG u k t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) (ab ++ au) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [cW] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : bA} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM aq kz : Nat} {ab au hs hs' : List Nat}
    (ht : bj u R T0 t) (hn : ∀ sx ∈ next, aw u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : aY u o)
    (hperm : (a :: b :: (ab ++ au)).Perm s)
    (hfit : (ab ++ au).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : aE u t.mts t.xts aq (ab ++ au))
    (hka : aE u t.mts t.xts kaM [a]) (hkb : aE u t.mts t.xts kbM [b])
    (hkz : aE u t.mts t.xts kz [nb o a b])
    (hchk : aK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
      a b (nb o a b) kaM kbM aq kz ab au hs = some hs') :
    aw u (W T0) k (bT (ab ++ au) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (ab ++ au)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (bT (ab ++ au) a b z ja jb).Nodup := by
    have n1 := cY jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((ab ++ au).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, cY ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (ab ++ au)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bq (ab ++ au) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aK at hchk
  dsimp only at hchk
  have cW : s.length - 2 = (ab ++ au).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set an := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := ag t.cuts
  set aj := ag (t.kws.map aP)
  set nx := ag next
  set m0 := Nat.lor aq kz
  cases h1 : ce u an k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab au a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : ce u an k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab au a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : ce u an k (s.length - 2) n0 n1 nl cuts aj t.perms nx ab au a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub cW hfit (ba hkR hkz) (bD (ab ++ au) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := ba (ba hkR hkz) hkb; rwa [List.append_assoc] at h) (bD (ab ++ au) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := ba (ba hkR hkz) hka; rwa [List.append_assoc] at h) (bD (ab ++ au) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub cW hfit (by have h := ba (ba hkR hkz) (ba hka hkb); rwa [List.append_assoc] at h) (bD (ab ++ au) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : bA} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM aq o : Nat} {ja jb : Bool}
    {ab au hs hs_out : List Nat}
    (ht : bj u R T t) (hn : ∀ sx ∈ next, aw u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : aY u o)
    (hperm : (a :: b :: (ab ++ au)).Perm s) (hfit : (ab ++ au).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : aE u t.mts t.xts aq (ab ++ au))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : bh u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
      s a ua va kaM b ub vb kbM aq ab au hs = some hs_out) :
    aw u (W T) k (bT (ab ++ au) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bN ha) (bN hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bh at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aK false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
          a b (Nat.land a b) kaM kbM aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) ab au hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := bH hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [aF, aF, bp, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aF, aF]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := bH hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [aF, bp, aF, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bp, bp]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
          a b (Nat.land a b) kaM kbM aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab au hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
            a b (Nat.lor a b) kaM kbM aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab au hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab au hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := bH hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aF, aF]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := bH hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bp, bp]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := bH hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@cu ua ub _ ha.1) (@cu va vb _ ha.2.1) (fun i j hi hj => by
              rw [bY, bY, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cQ, aF, cQ, aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := bH hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@cu ub ua _ hb.1) (@cu vb va _ hb.2.1) (fun i j hi hj => by
              rw [bY, bY, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cQ, aF, cQ, aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {an k ay n0 n1 nl : Nat} {cuts : List (List bv)} {aj : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ab : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → aE u P Q prefK ab →
    goBK u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM ab ws wsWs (aW ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (aq : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
      aE u P Q aq (pW ++ bW) ∧
      bh u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 aq pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs ab prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : aW tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), aW l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold aW; cases aW tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : aW (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold aW; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : aE u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ba hkP hsf_cov
        cases hpk_eq : bh u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) ab tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨ab, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : aE u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ab) := by
              have hc := ba (bN hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u an k ay n0 n1 nl cuts aj perms nx s a ua va kaM (hd.1 :: ab) tl tlWs (aW tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, aq, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: ab) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, aq, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {an k ay n0 n1 nl : Nat} {cuts : List (List bv)} {aj : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs ab : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → aE u P Q prefK ab →
    goAK u an k ay n0 n1 nl cuts aj perms nx s ab ws wsWs (aW ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (aq : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
        aE u P Q aq (pW ++ bW) ∧
        bh u an k ay n0 n1 nl cuts aj perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aq pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (aq : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (ab ++ ws.map Prod.fst) ∧
        aE u P Q aq (pW ++ bW) ∧
        bh u an k ay n0 n1 nl cuts aj perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aq pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs ab prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : aW tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), aW l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold aW; cases aW tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : aW (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold aW; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u an k ay n0 n1 nl cuts aj perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ab tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u an k ay n0 n1 nl cuts aj perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 ab tl tlWs (aW tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, aq, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ab prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, aq, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, aq, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs ab prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, aq, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : aE u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: ab) := by
              have hc := ba (bN hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u an k ay n0 n1 nl cuts aj perms nx s (hd.1 :: ab) tl tlWs (aW tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: ab) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: ab) ++ tl.map Prod.fst).Perm (ab ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, aq, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, aq, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, aq, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, aq, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : aC T R E = true) (ht : bj u R T t)
    (hn : ∀ sx ∈ next, aw u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bk t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) s hs = some hs_out) :
    aw u (W T) (k + 1) (s.map W).toFinset := by
  have b := bU hB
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
      (bk t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
        s [] winfo s (aW winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aE u t.mts t.xts aq (pW ++ bW) →
        bh u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next)
          s p1 u1 v1 k1 p2 u2 v2 k2 aq pW bW hs' = some hs_r →
        aY u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        aw u (W T) k (bT (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, aq, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, aq, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold bw at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (bw (s.map W) (W a) (W c) d ka kb).toFinset = (bT (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold bw bT; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold bw at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (bw (s.map W) (W a) (W c) d ka kb).toFinset = (bT (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold bw bT; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : aC T R E = true) (ht : bj u R T t)
    (hn : ∀ sx ∈ next, aw u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    bR u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bk t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) Ws hs = true →
    ae u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold bR at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (bk t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (ag t.cuts) (ag (t.kws.map aP)) t.perms (ag next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : bA) (n0 n1 bu M N aU bC an : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aU (Nat.pow 2 t.xts.length) &&
  Nat.beq bu (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq bC (bk t.xts.length t.mts.length) &&
  Nat.beq an (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def bf (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : bA)
    (n0 n1 bu M N aU bC an : Nat) (PM QM : List Nat) (cuts : List (List bv)) (aj : List (List KwM)) : Prop :=
  aC T R E = true ∧ bj u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aU = Nat.pow 2 t.xts.length ∧
  bu = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  bC = bk t.xts.length t.mts.length ∧
  an = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = ag t.cuts ∧ aj = ag (t.kws.map aP)
theorem aR {u R T E t n0 n1 bu M N aU bC an PM QM} (hB : aC T R E = true) (ht : bj u R T t)
    (hc : cfgChk t n0 n1 bu M N aU bC an PM QM = true) :
    bf u R T E t n0 n1 bu M N aU bC an PM QM (ag t.cuts) (ag (t.kws.map aP)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl bu M N aU bC an PM QM cuts aj nx}
    (hs : List Nat) (hC : bf u R T E t n0 n1 bu M N aU bC an PM QM cuts aj)
    (hI : ae u T k next) (hnl : nl = next.length) (hnx : nx = ag next)
    (h : bR u T k n0 n1 nl bu aU bC an PM QM cuts aj t.perms nx Wpart hs = true) :
    ae u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match cA cs i with | some v => v | none => 0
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def aA (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def az (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def cP (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def aH : List Sig := bB [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (aH.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => aH.getD i.val zero) = aH := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = aH.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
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
  | ⟨0, _⟩ => exact (aG r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (aG r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (aG r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (aG r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (aG r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (aG r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [aG]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates aH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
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
    (heq : ((execute C.gates aH).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates aH).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : aC (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, aZ g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !aZ g) ∧ be u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k aH.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := bU hB
  have goalEq : (execute C.gates aH).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (aG 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (aG 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bt; intro r; rw [cN, aG, aG]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates aH) C.output
  unfold c9 at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates aH legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold aH at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = aH.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run aH a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : aC T [0, 1, 2, 3, 4, 5] E = true) (low : bV u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬be u (W T) k aH.toFinset := by
  intro k small run
  have nd : aH.Nodup := (bU hB).2.2.1
  have steps := list_run run aH nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (cq (bU hB).2.2.2.2.2) steps (aH.map observe) aQ.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem bE (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
private lemma cr (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, aZ g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [aZ, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP aZ = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ aZ g = true ∧
      (∀ x ∈ pre, aZ x = false) ∧ (∀ x ∈ post, aZ x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : aZ g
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
      have hz0 : gs.countP aZ = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : aZ x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cV (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma cJ (p q : Nat) (hle : p &&& q = p) :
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
private lemma cD (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma cM (gs : List Gate) :
    gs.countP aZ + gs.countP (fun q => !aZ q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases aZ g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : aC Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bV true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aC (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP aZ := by
    by_contra hlt2
    have hle1 : C.gates.countP aZ ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aZ) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, aZ g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        bE C.gates (cr C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP aZ = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [aZ, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        bE pre (cr pre lgpre hpre) (x p0) (x p1) rfl (cJ p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        bE pre (cr pre lgpre hpre) (x p1) (x p2) rfl (cJ p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        bE pre (cr pre lgpre hpre) (x p2) (x p3) rfl (cJ p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [cV, cV]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [cV, cV]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := cD g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := cD g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply bE post (cr post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := cD g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply bE post (cr post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aZ q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : aC Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bV true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aC (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP aZ := by
    by_contra hlt2
    have h0 : C.gates.countP aZ = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, aZ g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      bE C.gates (cr C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aZ q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : aC Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : bV true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : aC (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := cM C.gates
  have lt : C.gates.countP (fun q => !aZ q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = bX true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold bX
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bv) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : bv) :
    cutEvalQ k rest a b z ka kb c = cZ true k rest a b z ka kb c := by
  unfold cutEvalQ cZ; rw [cutRestQ_eq]
  cases bX true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = cA cs i := by
  unfold get16Q cA; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else bG true k n0 n1 nl cuts aj perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts aj perms nx rest a b z ka kb i = bG true k n0 n1 nl cuts aj perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold bG; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (cA cuts i) : Bool) = (match cA cuts i with | some c => cZ true k rest a b z ka kb c | none => false)
    cases cA cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def cB (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab au : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add ay (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m an)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts aj perms nx (appQ ab au) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts aj perms nx (appQ ab au) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (ab au : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ an k ay n0 n1 nl cuts aj perms nx ab au a b z ka kb m hs = ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z ka kb m hs := by
  unfold chkBrQ ce
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add ay (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m an
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb p then some (p :: hs') else _) = (if bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb p = true then _ else _)
        cases bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb h then _ else none) = (if bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb h = true then _ else none)
            cases bG true k n0 n1 nl cuts aj perms nx (ab ++ au) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aq kz : Nat) (ab au hs : List Nat) : Option (List Nat) :=
  cB (chkBrQ an k ay n0 n1 nl cuts aj perms nx ab au a b z true true (Nat.lor (Nat.lor aq kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  cB (chkBrQ an k ay n0 n1 nl cuts aj perms nx ab au a b z true false (Nat.lor (Nat.lor aq kz) kaM) hs1) fun hs2 =>
  cB (chkBrQ an k ay n0 n1 nl cuts aj perms nx ab au a b z false true (Nat.lor (Nat.lor aq kz) kbM) hs2) fun hs3 =>
  chkBrQ an k ay n0 n1 nl cuts aj perms nx ab au a b z false false (Nat.lor aq kz) hs3
theorem chkOpQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM aq kz : Nat) (ab au hs : List Nat) :
    chkOpQ an k ay n0 n1 nl cuts aj perms nx a b z kaM kbM aq kz ab au hs = aK true an k ay n0 n1 nl cuts aj perms nx a b z kaM kbM aq kz ab au hs := by
  unfold chkOpQ aK
  simp only [chkBrQ_eq]
  cases ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z true true (Nat.lor (Nat.lor aq kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change cB (ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z true false (Nat.lor (Nat.lor aq kz) kaM) hs1) _ = _
    dsimp only
    cases ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z true false (Nat.lor (Nat.lor aq kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change cB (ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z false true (Nat.lor (Nat.lor aq kz) kbM) hs2) _ = _
      dsimp only
      cases ce true an k ay n0 n1 nl cuts aj perms nx ab au a b z false true (Nat.lor (Nat.lor aq kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM aq kz : Nat) (ab au hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ an k ay n0 n1 nl cuts aj perms nx a b z kaM kbM aq kz ab au hs
theorem zQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM aq kz : Nat) (ab au hs : List Nat) :
    zQ an k ay n0 n1 nl cuts aj perms nx s a b z kaM kbM aq kz ab au hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else aK true an k ay n0 n1 nl cuts aj perms nx a b z kaM kbM aq kz ab au hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aq : Nat) (ab au hs : List Nat) : Option (List Nat) :=
  cB (zQ an k ay n0 n1 nl cuts aj perms nx s a b (Nat.land a b) kaM kbM aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab au hs) fun hs1 =>
  cB (zQ an k ay n0 n1 nl cuts aj perms nx s a b (Nat.lor a b) kaM kbM aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab au hs1) fun hs2 =>
  cB (zQ an k ay n0 n1 nl cuts aj perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab au hs2) fun hs3 =>
  zQ an k ay n0 n1 nl cuts aj perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) ab au hs3
theorem pairQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM aq : Nat) (ab au hs : List Nat) :
    pairQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM aq ab au hs = bh true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM aq ab au hs := by
  unfold pairQ bh
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else aK true an k ay n0 n1 nl cuts aj perms nx a b (Nat.land a b) kaM kbM aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) ab au hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [cB]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else aK true an k ay n0 n1 nl cuts aj perms nx a b (Nat.lor a b) kaM kbM aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) ab au hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else aK true an k ay n0 n1 nl cuts aj perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) ab au hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih ab bsW sfs prefK hs => List.rec (some hs) (fun _ au _ => List.rec (some hs) (fun _ sf' _ =>
      cB (pairQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ab au hs)
        fun hs' => ih (x.1 :: ab) au sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (ab bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM bs ab bsW sfs prefK hs = goBK true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM ab bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro ab bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w au =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change cB (pairQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) ab au hs)
          (fun hs' => goBQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM bs (b :: ab) au sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, cB (bh true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab au hs)
            (fun hs' => goBQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM bs (b :: ab) au sf' (Nat.lor prefK kbM) hs') =
            (match bh true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab au hs with
              | none => none
              | some hs' => goBK true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM (b :: ab) bs au sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases bh true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM b ub vb kbM kR ab au hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih ab asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      cB (goBQ an k ay n0 n1 nl cuts aj perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs ab asWs sf' prefK hs)
        fun hs' => ih (x.1 :: ab) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (an k ay n0 n1 nl : Nat) (cuts : List (List bv)) (aj : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (ab asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ an k ay n0 n1 nl cuts aj perms nx s as_ ab asW sfs prefK hs = goAK true an k ay n0 n1 nl cuts aj perms nx s ab as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro ab asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change cB (goBQ an k ay n0 n1 nl cuts aj perms nx s a ua va kaM xs ab asWs sf' prefK hs)
          (fun hs' => goAQ an k ay n0 n1 nl cuts aj perms nx s xs (a :: ab) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true an k ay n0 n1 nl cuts aj perms nx s a ua va kaM ab xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ an k (s.length - 2) n0 n1 nl cuts aj perms nx s (s.map (mkWI true bu aU bC an PM QM)) [] s (aW (s.map (mkWI true bu aU bC an PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs = stOK true T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl bu aU bC an : Nat) (PM QM : List Nat)
    (cuts : List (List bv)) (aj : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx ss hs = bR true T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold bR; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx ss hs') (stQ T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold bR
    cases stOK true T k n0 n1 nl bu aU bC an PM QM cuts aj perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem ap {R T E t k next Wpart n0 n1 nl bu M N aU bC an PM QM cuts aj nx}
    (hs : List Nat) (hC : bf true R T E t n0 n1 bu M N aU bC an PM QM cuts aj)
    (hI : ae true T k next) (hnl : nl = next.length) (hnx : nx = ag next)
    (h : loopQ T k n0 n1 nl bu aU bC an PM QM cuts aj t.perms nx Wpart hs = true) :
    ae true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s0_B : aC s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List bd := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, ac true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s0_t : bA := (s0_C.map (bJ true s0_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s0_tp : bj true s0_R s0_T s0_t := bc (aT s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := ag s0_t.cuts
def s0_K16 := ag (s0_t.kws.map aP)
theorem s0_cfg : bf true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := aR s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc],[0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := az s0_W 15 [0x1319213092130433,0x4913625323913292,0x179306913059130,0x9302993028938713,45690922]
theorem s0_l_2 : ae true s0_T 2 s0_d_2 := ap (nl := 0) (nx := []) (aA s0_P_2 0 []) s0_cfg (aD true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := ag s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := [[5,10,0,1,2,3,4,6,7]]
def s0_d_3 : List (List Nat) := az s0_W 12 [0x21c940421402134,0x6021402154021d94,0x2714021f94021e94,0x11a40210a4802140,2]
theorem s0_l_3 : ae true s0_T 3 s0_d_3 := ap (nl := 15) (nx := s0_x_2) (aA s0_P_3 17 [0xf800f870065432,0xfd00fc00fb00f119,3584]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := ag s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s0_d_4 : List (List Nat) := az s0_W 1 [531]
theorem s0_l_4 : ae true s0_T 4 s0_d_4 := ap (nl := 12) (nx := s0_x_3) (aA s0_P_4 12 [0xf900f876543210,721146]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
theorem s0_L : bV true s0_R s0_T 5 := aJ s0_B s0_l_4 (by decide +kernel)
def s1_T : Nat := 3073753647438899880
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : aC s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : ac true s1_R s1_T (43690,5,[1,2,3],false) := ak (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List bd := [(43690,5,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, ac true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := cP 1 [0]
def s1_t : bA := (s1_C.map (bJ true s1_Z),[],[[]],[3,5,7,9,11,13],[1,6,10,12,15])
set_option maxRecDepth 100000 in
theorem s1_tp : bj true s1_R s1_T s1_t := bc (aT s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,128,512,2048,8192]
def s1_QM : List Nat := [2,64,1024,4096,32768]
def s1_C16 := ag s1_t.cuts
def s1_K16 := ag (s1_t.kws.map aP)
theorem s1_cfg : bf true s1_R s1_T s1_E s1_t 1 1 31 6 5 32 34636833 1073741823 s1_PM s1_QM s1_C16 s1_K16 := aR s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s1_P_5 : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := az s1_W 1 [205060]
theorem s1_l_5 : ae true s1_T 5 s1_d_5 := ap (nl := 0) (nx := []) (aA s1_P_5 1 [0]) s1_cfg (aD true s1_T 4) rfl rfl (by decide +kernel)
theorem s1_L : bV true s1_R s1_T 6 := aJ s1_B s1_l_5 (by decide +kernel)
def s2_T : Nat := 4611193429701836798
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s2_B : aC s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : ac true s2_R s2_T (21845,5,[1,2,3],false) := ak (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List bd := [(21845,5,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, ac true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := cP 1 [0]
def s2_t : bA := (s2_C.map (bJ true s2_Z),[],[[]],[1,2,4,7,8,11,13],[0,15])
set_option maxRecDepth 100000 in
theorem s2_tp : bj true s2_R s2_T s2_t := bc (aT s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,128,256,2048,8192]
def s2_QM : List Nat := [1,32768]
def s2_C16 := ag s2_t.cuts
def s2_K16 := ag (s2_t.kws.map aP)
theorem s2_cfg : bf true s2_R s2_T s2_E s2_t 1 1 3 7 2 4 5461 16383 s2_PM s2_QM s2_C16 s2_K16 := aR s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P_5 : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := az s2_W 1 [205060]
theorem s2_l_5 : ae true s2_T 5 s2_d_5 := ap (nl := 0) (nx := []) (aA s2_P_5 1 [0]) s2_cfg (aD true s2_T 4) rfl rfl (by decide +kernel)
theorem s2_L : bV true s2_R s2_T 6 := aJ s2_B s2_l_5 (by decide +kernel)
def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : aC s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List bd := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, ac true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s3_t : bA := (s3_C.map (bJ true s3_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s3_tp : bj true s3_R s3_T s3_t := bc (aT s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := ag s3_t.cuts
def s3_K16 := ag (s3_t.kws.map aP)
theorem s3_cfg : bf true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := aR s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := az s3_W 1 [8451]
theorem s3_l_2 : ae true s3_T 2 s3_d_2 := ap (nl := 0) (nx := []) (aA s3_P_2 0 []) s3_cfg (aD true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L : bV true s3_R s3_T 3 := aJ s3_B s3_l_2 (by decide +kernel)
def s4_T : Nat := 3381903059778989802
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s4_B : aC s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : ac true s4_R s4_T (1431655765,6,[1,2,3,4],false) := ak (w := 0) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : ac true s4_R s4_T (3435973836,6,[0,2,3,4],false) := ak (w := 2) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_2 : ac true s4_R s4_T (4042260480,3,[0,1,3],false) := ak (w := 20) s4_B s3_B s3_L (by decide +kernel)
theorem s4_s_3 : ac true s4_R s4_T (4278190080,3,[0,1,2],false) := ak (w := 24) s4_B s3_B s3_L (by decide +kernel)
theorem s4_s_4 : ac true s4_R s4_T (4026593280,3,[0,1,4],false) := ak (w := 12) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List bd := [(1431655765,6,[1,2,3,4],false),(3435973836,6,[0,2,3,4],false),(4042260480,3,[0,1,3],false),(4278190080,3,[0,1,2],false),(4026593280,3,[0,1,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, ac true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := cP 53 [1100048695360,0x1211021111021011,0x1103101102131102,0x313110312110311,0x2211032111032011,0x1002101003231103,0x1210210320100310,0x1221043121221021,0x2104312132104322,0x311310210432213,0x2231221042131221,0x3132104213132104,0x2210321320210422,0x1041232221041132,0x4123232104113232,0x2100211100213100,0x31210031110021,0x3221003211003131,0x210211200323100,0x3221320043221220,0x3122003103112004,0x1200422313200422,0x41232220032032,68301362]
def s4_t : bA := (s4_C.map (bJ true s4_Z),[],[[]],[3,6,10,13,14,15,18,21,22,23,25,26,27,29],[2,4,8,12,16,20,24,28,30,31])
set_option maxRecDepth 100000 in
theorem s4_tp : bj true s4_R s4_T s4_t := bc (aT s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,64,1024,8192,16384,32768,262144,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s4_QM : List Nat := [4,16,256,4096,65536,1048576,16777216,268435456,1073741824,2147483648]
def s4_C16 := ag s4_t.cuts
def s4_K16 := ag (s4_t.kws.map aP)
theorem s4_cfg : bf true s4_R s4_T s4_E s4_t 53 53 1023 14 10 1024 (ofL [1127000493261825,1127000493261825,1025]) (ofL [1152921504606846975,1152921504606846975,1048575]) s4_PM s4_QM s4_C16 s4_K16 := aR s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf000f000f000f000,0xfff0fff0fff0fff0,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xff000000ff000000,0xffffff00ffffff00,0xf0000000f0000000,0xffff00f0ffff00f0,0xff0f0000ff0f0000,0xffff0f00ffff0f00,0xf0ff0000f0ff0000],[0xff00fff0ff00fff0,0xff000f00ff000f00,0xff0fff00ff0fff00,0xf000ff00f000ff00,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xf000f000f000f0,0xf000f000f000f00,0xf0f00000f0f0,0xf0f00000f0f0000,0xff000000ff00,0xff000000ff0000]]
def s4_P_5 : List (List Nat) := [[0,1,2,44,20,21,45,22,23]]
def s4_d_5 : List (List Nat) := az s4_W 16 [0x546510543229106,0x2105493210539321,0x8371053692105593,0x548921054792105,0x210542a910549921,0xc910543b91051909,0x43e910543d910543]
theorem s4_l_5 : ae true s4_T 5 s4_d_5 := ap (nl := 0) (nx := []) (aA s4_P_5 51 [0xf28107615104301,0x910ff20f02810fe2,0xb10f030f1a10f020,0xd10f130f0c10f02,0x2f10f10e10f230f1,0xf0120f02020f330f,4330681392]) s4_cfg (aD true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := ag s4_d_5
theorem s4_n_5 : 16 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[1,0,2,53,54,37,7,35,8]]
def s4_d_6 : List (List Nat) := az s4_W 12 [0x9646321064325106,0x6432100a643210f,0x1a6843210643271,0x2106432102a64321,0x3a6194321064309,73809090986785]
theorem s4_l_6 : ae true s4_T 6 s4_d_6 := ap (nl := 16) (nx := s4_x_5) (aA s4_P_6 104 [0xf2041031500f110f,0xf0165041600f420,0xf21870165830f73,0xf210f2187a30f93,0x620f1b30f2023090,0xf720f0b30f21a00f,0x20fd30fc30f02b00,0xc00f820f120b00f7,0xf820f2f30fe30f1,0x203d00f310f101c0,0x1e00f920f040f01,0x40f2f00fa20f040f,0x2f00fa20f0240f1,0x40f340f1010fb20f,1104069922564]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := ag s4_d_6
theorem s4_n_6 : 12 = s4_d_6.length := by decide +kernel
def s4_P_7 : List (List Nat) := [[4,3,53,54,55,56,57,58,59]]
def s4_d_7 : List (List Nat) := az s4_W 1 [4399365]
theorem s4_l_7 : ae true s4_T 7 s4_d_7 := ap (nl := 12) (nx := s4_x_6) (aA s4_P_7 14 [0x30fc30f876543210,71464782803197]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
theorem s4_L : bV true s4_R s4_T 8 := aJ s4_B s4_l_7 (by decide +kernel)
def s5_T : Nat := 9272490169774014638
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s5_B : aC s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : ac true s5_R s5_T (52428,3,[3,2,0],true) := ak (w := 2) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List bd := [(52428,3,[3,2,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, ac true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := cP 1 [0]
def s5_t : bA := (s5_C.map (bJ true s5_Z),[],[[]],[1,2,5,15],[0,6,10,11,13,14])
set_option maxRecDepth 100000 in
theorem s5_tp : bj true s5_R s5_T s5_t := bc (aT s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,32,32768]
def s5_QM : List Nat := [1,64,1024,2048,8192,16384]
def s5_C16 := ag s5_t.cuts
def s5_K16 := ag (s5_t.kws.map aP)
theorem s5_cfg : bf true s5_R s5_T s5_E s5_t 1 1 63 4 6 64 266305 16777215 s5_PM s5_QM s5_C16 s5_K16 := aR s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_4 : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := az s5_W 1 [205060]
theorem s5_l_4 : ae true s5_T 4 s5_d_4 := ap (nl := 0) (nx := []) (aA s5_P_4 1 [0]) s5_cfg (aD true s5_T 3) rfl rfl (by decide +kernel)
theorem s5_L : bV true s5_R s5_T 5 := aJ s5_B s5_l_4 (by decide +kernel)
def s6_T : Nat := 9223524845348752122
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,1,17)]
theorem s6_B : aC s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : ac true s6_R s6_T (3435973836,5,[0,2,3,4],false) := ak (w := 2) s6_B s5_B s5_L (by decide +kernel)
theorem s6_s_1 : ac true s6_R s6_T (3233857728,3,[4,3,0],true) := ak (w := 6) s6_B s3_B s3_L (by decide +kernel)
theorem s6_s_2 : ac true s6_R s6_T (2852170240,3,[4,2,1],true) := ak (w := 9) s6_B s3_B s3_L (by decide +kernel)
theorem s6_s_3 : ac true s6_R s6_T (2694881440,3,[4,3,1],true) := ak (w := 5) s6_B s3_B s3_L (by decide +kernel)
theorem s6_s_4 : ac true s6_R s6_T (13107,3,[0,2,3],false) := ak (w := 0) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List bd := [(3435973836,5,[0,2,3,4],false),(3233857728,3,[4,3,0],true),(2852170240,3,[4,2,1],true),(2694881440,3,[4,3,1],true),(13107,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, ac true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := cP 5 [4507997674012720]
def s6_t : bA := (s6_C.map (bJ true s6_Z),[],[[]],[1,3,4,5,6,9,11,15,31],[2,8,12,13,14,21,22,23,27,29,30])
set_option maxRecDepth 100000 in
theorem s6_tp : bj true s6_R s6_T s6_t := bc (aT s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,512,2048,32768,2147483648]
def s6_QM : List Nat := [4,256,4096,8192,16384,2097152,4194304,8388608,134217728,536870912,1073741824]
def s6_C16 := ag s6_t.cuts
def s6_K16 := ag (s6_t.kws.map aP)
theorem s6_cfg : bf true s6_R s6_T s6_E s6_t 5 5 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s6_PM s6_QM s6_C16 s6_K16 := aR s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf000f000f000f000,0xfffff000fffff000,0xcc00cc00cc00cc00,0x30f030f030f030f0,0xc000c000c000c000,0xf0f00000f0f0,0x8a0a8a0a8a0a8a0a,0xfff00000fff0000,0x8888888888888888,0xaaaa0000aaaa,0xc0c0c0c0c0c0c0c0],[0xf000f000f000f0,0xff000000ff00]]
def s6_P_3 : List (List Nat) := []
def s6_d_3 : List (List Nat) := az s6_W 4 [0x6170425084231294,6359300]
theorem s6_l_3 : ae true s6_T 3 s6_d_3 := ap (nl := 0) (nx := []) (aA s6_P_3 0 []) s6_cfg (aD true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := ag s6_d_3
theorem s6_n_3 : 4 = s6_d_3.length := by decide +kernel
def s6_P_4 : List (List Nat) := [[6,7,8,5]]
def s6_d_4 : List (List Nat) := az s6_W 7 [0x1405215705231085,0x5615405215090563,655315726319673]
theorem s6_l_4 : ae true s6_T 4 s6_d_4 := ap (nl := 4) (nx := s6_x_3) (aA s6_P_4 8 [570494979]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := ag s6_d_4
theorem s6_n_4 : 7 = s6_d_4.length := by decide +kernel
def s6_P_5 : List (List Nat) := [[3,0,1,4,6,11,2,5,7]]
def s6_d_5 : List (List Nat) := az s6_W 9 [0x5231405962310495,0x5406231705231690,0x2140795215405231,0x2314089623140196]
theorem s6_l_5 : ae true s6_T 5 s6_d_5 := ap (nl := 7) (nx := s6_x_4) (aA s6_P_5 34 [0x4270203030101216,0xf23800f1208430,5502475567353]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := ag s6_d_5
theorem s6_n_5 : 9 = s6_d_5.length := by decide +kernel
def s6_P_6 : List (List Nat) := [[0,1,3,2,5,6,7,8,9]]
def s6_d_6 : List (List Nat) := az s6_W 1 [2298885]
theorem s6_l_6 : ae true s6_T 6 s6_d_6 := ap (nl := 9) (nx := s6_x_5) (aA s6_P_6 21 [0x1a00f87635021043,0xf12c00f020b00f,13]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
theorem s6_L : bV true s6_R s6_T 7 := aJ s6_B s6_l_6 (by decide +kernel)
def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B : aC s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List bd := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, ac true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s7_t : bA := (s7_C.map (bJ true s7_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s7_tp : bj true s7_R s7_T s7_t := bc (aT s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,32,128]
def s7_QM : List Nat := [2,16,64]
def s7_C16 := ag s7_t.cuts
def s7_K16 := ag (s7_t.kws.map aP)
theorem s7_cfg : bf true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := aR s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_2 : List (List Nat) := []
def s7_d_2 : List (List Nat) := az s7_W 1 [8451]
theorem s7_l_2 : ae true s7_T 2 s7_d_2 := ap (nl := 0) (nx := []) (aA s7_P_2 0 []) s7_cfg (aD true s7_T 1) rfl rfl (by decide +kernel)
theorem s7_L : bV true s7_R s7_T 3 := aJ s7_B s7_l_2 (by decide +kernel)
def s8_T : Nat := 38485896278358712
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem s8_B : aC s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : ac true s8_R s8_T (255,3,[0,2,1],false) := ak (w := 0) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_1 : ac true s8_R s8_T (168430090,3,[1,3,4],false) := ak (w := 1) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_2 : ac true s8_R s8_T (15728880,3,[4,1,0],true) := ak (w := 4) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List bd := [(255,3,[0,2,1],false),(168430090,3,[1,3,4],false),(15728880,3,[4,1,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, ac true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := cP 3 [131088]
def s8_t : bA := (s8_C.map (bJ true s8_Z),[],[[]],[3,4,5,9,11,12,15,23],[1,6,8,10,14,17,20,21,22,25,31])
set_option maxRecDepth 100000 in
theorem s8_tp : bj true s8_R s8_T s8_t := bc (aT s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,512,2048,4096,32768,8388608]
def s8_QM : List Nat := [2,64,256,1024,16384,131072,1048576,2097152,4194304,33554432,2147483648]
def s8_C16 := ag s8_t.cuts
def s8_K16 := ag (s8_t.kws.map aP)
theorem s8_cfg : bf true s8_R s8_T s8_E s8_t 3 3 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s8_PM s8_QM s8_C16 s8_K16 := aR s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaa00aa00aa00aa,0x3030303030303030,0xaa88aa88aa88aa88,0x8888888888888888,0xaa00aa00aa00aa00,0xaaaa0000aaaa,0xfcfcfcfcfcfcfcfc,0xfffff0f0fffff0f0,0xffccffccffccffcc,0xcc00cc00cc00cc,0xfcfc0000fcfc],[0xffff3030ffff3030,0xffff00ccffff00cc,0xff00ffccff00ffcc,0x3333303033333030,0xccccfcfcccccfcfc,0x2222222222222222,0xffffccccffffcccc,0xcccc0000cccc,0xf0f00000f0f0]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := az s8_W 1 [14180]
theorem s8_l_3 : ae true s8_T 3 s8_d_3 := ap (nl := 0) (nx := []) (aA s8_P_3 0 []) s8_cfg (aD true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := ag s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[3,0]]
def s8_d_4 : List (List Nat) := az s8_W 13 [0x5504151950410985,0x2695390125502912,0x4932657903125031,0x2503417503265950,0x2a95099412589341,15989887025]
theorem s8_l_4 : ae true s8_T 4 s8_d_4 := ap (nl := 1) (nx := s8_x_3) (aA s8_P_4 3 [1]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := ag s8_d_4
theorem s8_n_4 : 13 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,9,10]]
def s8_d_5 : List (List Nat) := az s8_W 14 [0x503412c960341286,0x2550341256041209,0x2912503412196041,0x493412603126503,0xd903412603412596,0x5390312503412e96,201465]
theorem s8_l_5 : ae true s8_T 5 s8_d_5 := ap (nl := 13) (nx := s8_x_4) (aA s8_P_5 47 [0x4654020103101301,0x7800f010700f1051,0x182c00f017b00f8,0xf0e00f61d00f01,4143]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := ag s8_d_5
theorem s8_n_5 : 14 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s8_d_6 : List (List Nat) := az s8_W 1 [213285]
theorem s8_l_6 : ae true s8_T 6 s8_d_6 := ap (nl := 14) (nx := s8_x_5) (aA s8_P_6 27 [0x900f180276051403,0xfc00fb00f2a00f0,0xf0f00f101e00fd0,513]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
theorem s8_L : bV true s8_R s8_T 7 := aJ s8_B s8_l_6 (by decide +kernel)
def s9_T : Nat := 16918593107414149834
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s9_B : aC s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List bd := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, ac true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s9_t : bA := (s9_C.map (bJ true s9_Z),[],[[]],[1,6,13,14],[4,5,8,10,12])
set_option maxRecDepth 100000 in
theorem s9_tp : bj true s9_R s9_T s9_t := bc (aT s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,64,8192,16384]
def s9_QM : List Nat := [16,32,256,1024,4096]
def s9_C16 := ag s9_t.cuts
def s9_K16 := ag (s9_t.kws.map aP)
theorem s9_cfg : bf true s9_R s9_T s9_E s9_t 0 0 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := aR s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := az s9_W 1 [205060]
theorem s9_l_3 : ae true s9_T 3 s9_d_3 := ap (nl := 0) (nx := []) (aA s9_P_3 0 []) s9_cfg (aD true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L : bV true s9_R s9_T 4 := aJ s9_B s9_l_3 (by decide +kernel)
def s10_T : Nat := 16918030148870662856
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s10_B : aC s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List bd := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, ac true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s10_t : bA := (s10_C.map (bJ true s10_Z),[],[[]],[3,9,13,14],[1,2,10,12])
set_option maxRecDepth 100000 in
theorem s10_tp : bj true s10_R s10_T s10_t := bc (aT s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,512,8192,16384]
def s10_QM : List Nat := [2,4,1024,4096]
def s10_C16 := ag s10_t.cuts
def s10_K16 := ag (s10_t.kws.map aP)
theorem s10_cfg : bf true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := aR s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := az s10_W 1 [205060]
theorem s10_l_3 : ae true s10_T 3 s10_d_3 := ap (nl := 0) (nx := []) (aA s10_P_3 0 []) s10_cfg (aD true s10_T 2) rfl rfl (by decide +kernel)
theorem s10_L : bV true s10_R s10_T 4 := aJ s10_B s10_l_3 (by decide +kernel)
def s11_T : Nat := 16918030320669354736
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9),(4,3,19)]
theorem s11_B : aC s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : ac true s11_R s11_T (65535,4,[2,0,3,1],false) := ak (w := 0) s11_B s9_B s9_L (by decide +kernel)
theorem s11_s_1 : ac true s11_R s11_T (4294901760,4,[0,1,2,3],false) := ak (w := 16) s11_B s10_B s10_L (by decide +kernel)
theorem s11_s_2 : ac true s11_R s11_T (808464432,3,[4,3,0],true) := ak (w := 4) s11_B s3_B s3_L (by decide +kernel)
theorem s11_s_3 : ac true s11_R s11_T (11141290,3,[1,2,4],false) := ak (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List bd := [(65535,4,[2,0,3,1],false),(4294901760,4,[0,1,2,3],false),(808464432,3,[4,3,0],true),(11141290,3,[1,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, ac true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := cP 4 [536936496]
def s11_t : bA := (s11_C.map (bJ true s11_Z),[],[[]],[4,5,9,11,14,19,22,23,29],[1,3,10,12,17,18,20,21,28])
set_option maxRecDepth 100000 in
theorem s11_tp : bj true s11_R s11_T s11_t := bc (aT s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,512,2048,16384,524288,4194304,8388608,536870912]
def s11_QM : List Nat := [2,8,1024,4096,131072,262144,1048576,2097152,268435456]
def s11_C16 := ag s11_t.cuts
def s11_K16 := ag (s11_t.kws.map aP)
theorem s11_cfg : bf true s11_R s11_T s11_E s11_t 4 4 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s11_PM s11_QM s11_C16 s11_K16 := aR s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffff00ffffff00,0xaa88aa88aa88aa88,0xffccffccffccffcc,0xaa0aaa0aaa0aaa0a,0x2222222222222222,0xa0a0a0a0a0a0a0a0,0xf000f000f000f0,0xff000000ff0000]]
def s11_P_3 : List (List Nat) := []
def s11_d_3 : List (List Nat) := az s11_W 1 [331876]
theorem s11_l_3 : ae true s11_T 3 s11_d_3 := ap (nl := 0) (nx := []) (aA s11_P_3 0 []) s11_cfg (aD true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := ag s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
def s11_P_4 : List (List Nat) := [[4]]
def s11_d_4 : List (List Nat) := az s11_W 3 [0x1085571035421065,66]
theorem s11_l_4 : ae true s11_T 4 s11_d_4 := ap (nl := 1) (nx := s11_x_3) (aA s11_P_4 1 [0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := ag s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[0,5,1,4,6,3]]
def s11_d_5 : List (List Nat) := az s11_W 6 [0x4210319642103096,0x5421032964721036,36297730498819]
theorem s11_l_5 : ae true s11_T 5 s11_d_5 := ap (nl := 3) (nx := s11_x_4) (aA s11_P_5 10 [22012903683]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := ag s11_d_5
theorem s11_n_5 : 6 = s11_d_5.length := by decide +kernel
def s11_P_6 : List (List Nat) := [[2,0,3,1,4,5,6,7,8]]
def s11_d_6 : List (List Nat) := az s11_W 1 [4329525]
theorem s11_l_6 : ae true s11_T 6 s11_d_6 := ap (nl := 6) (nx := s11_x_5) (aA s11_P_6 25 [0x1230160132105410,0x900f28323270]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
theorem s11_L : bV true s11_R s11_T 7 := aJ s11_B s11_l_6 (by decide +kernel)
def s12_T : Nat := 624022309751552252
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s12_B : aC s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : ac true s12_R s12_T (3435973836,5,[4,3,2,0],true) := ak (w := 2) s12_B s5_B s5_L (by decide +kernel)
theorem s12_s_1 : ac true s12_R s12_T (2863267840,3,[1,2,3],false) := ak (w := 17) s12_B s3_B s3_L (by decide +kernel)
theorem s12_s_2 : ac true s12_R s12_T (2852170240,3,[1,2,4],false) := ak (w := 9) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List bd := [(3435973836,5,[4,3,2,0],true),(2863267840,3,[1,2,3],false),(2852170240,3,[1,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, ac true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := cP 5 [0x210100010020000,135696]
def s12_t : bA := (s12_C.map (bJ true s12_Z),[],[[]],[2,4,11,12,13,21,23,27],[0,9,10,17,18,20,25,26,29,31])
set_option maxRecDepth 100000 in
theorem s12_tp : bj true s12_R s12_T s12_t := bc (aT s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,2048,4096,8192,2097152,8388608,134217728]
def s12_QM : List Nat := [1,512,1024,131072,262144,1048576,33554432,67108864,536870912,2147483648]
def s12_C16 := ag s12_t.cuts
def s12_K16 := ag (s12_t.kws.map aP)
theorem s12_cfg : bf true s12_R s12_T s12_E s12_t 5 5 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s12_PM s12_QM s12_C16 s12_K16 := aR s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0x4c4c4c4c4c4c4c4c,0xf500f500f500f500,0xf5f50000f5f50000,0xaaa0aaa0aaa0aaa,0xccc0ccc0ccc0ccc,0xf0ff0000f0ff0000,0xc0ccccc0c0ccccc,0xf000ff00f000ff00,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c],[0xf000f000f000f000,0xf000f000f000f00,0xf0f00000f0f00000,0xf0f00000f0f0000,0xff000000ff000000]]
def s12_P_4 : List (List Nat) := []
def s12_d_4 : List (List Nat) := az s12_W 8 [0x415360415320155,0x5320109532048527,0x4153201295219041,12345]
theorem s12_l_4 : ae true s12_T 4 s12_d_4 := ap (nl := 0) (nx := []) (aA s12_P_4 0 []) s12_cfg (aD true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := ag s12_d_4
theorem s12_n_4 : 8 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[1,0,2,5,6,7,8,3,9]]
def s12_d_5 : List (List Nat) := az s12_W 8 [0x3204159632041496,0x6320794163201695,0x6320994163204189,0x32b9041632041a9]
theorem s12_l_5 : ae true s12_T 5 s12_d_5 := ap (nl := 8) (nx := s12_x_4) (aA s12_P_5 17 [0xa00f287601524031,0xc00f0b00f400f]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := ag s12_d_5
theorem s12_n_5 : 8 = s12_d_5.length := by decide +kernel
def s12_P_6 : List (List Nat) := [[1,0,2,5,6,7,8,9,10]]
def s12_d_6 : List (List Nat) := az s12_W 1 [3277845]
theorem s12_l_6 : ae true s12_T 6 s12_d_6 := ap (nl := 8) (nx := s12_x_5) (aA s12_P_6 15 [0xb00f287065124031,49167]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
theorem s12_L : bV true s12_R s12_T 7 := aJ s12_B s12_l_6 (by decide +kernel)
def s13_T : Nat := 623758066183571624
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s13_B : aC s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List bd := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, ac true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s13_t : bA := (s13_C.map (bJ true s13_Z),[],[[]],[3,5,7,11],[1,2,6,15])
set_option maxRecDepth 100000 in
theorem s13_tp : bj true s13_R s13_T s13_t := bc (aT s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048]
def s13_QM : List Nat := [2,4,64,32768]
def s13_C16 := ag s13_t.cuts
def s13_K16 := ag (s13_t.kws.map aP)
theorem s13_cfg : bf true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := aR s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := az s13_W 1 [205060]
theorem s13_l_3 : ae true s13_T 3 s13_d_3 := ap (nl := 0) (nx := []) (aA s13_P_3 0 []) s13_cfg (aD true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L : bV true s13_R s13_T 4 := aJ s13_B s13_l_3 (by decide +kernel)
def s14_T : Nat := 3381691970726276846
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s14_B : aC s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : ac true s14_R s14_T (61680,3,[0,1,3],false) := ak (w := 4) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List bd := [(61680,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, ac true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := cP 1 [0]
def s14_t : bA := (s14_C.map (bJ true s14_Z),[],[[]],[6,10,13],[8,12,14,15])
set_option maxRecDepth 100000 in
theorem s14_tp : bj true s14_R s14_T s14_t := bc (aT s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,1024,8192]
def s14_QM : List Nat := [256,4096,16384,32768]
def s14_C16 := ag s14_t.cuts
def s14_K16 := ag (s14_t.kws.map aP)
theorem s14_cfg : bf true s14_R s14_T s14_E s14_t 1 1 15 3 4 16 273 4095 s14_PM s14_QM s14_C16 s14_K16 := aR s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := az s14_W 1 [205060]
theorem s14_l_3 : ae true s14_T 3 s14_d_3 := ap (nl := 0) (nx := []) (aA s14_P_3 1 [0]) s14_cfg (aD true s14_T 2) rfl rfl (by decide +kernel)
theorem s14_L : bV true s14_R s14_T 4 := aJ s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 624021948974299304
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem s15_B : aC s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : ac true s15_R s15_T (4294901760,4,[0,1,2,3],false) := ak (w := 16) s15_B s13_B s13_L (by decide +kernel)
theorem s15_s_1 : ac true s15_R s15_T (65535,4,[0,2,3,1],false) := ak (w := 0) s15_B s10_B s10_L (by decide +kernel)
theorem s15_s_2 : ac true s15_R s15_T (2863311530,4,[1,2,3,4],false) := ak (w := 1) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_3 : ac true s15_R s15_T (3233857728,3,[0,3,4],false) := ak (w := 6) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List bd := [(4294901760,4,[0,1,2,3],false),(65535,4,[0,2,3,1],false),(2863311530,4,[1,2,3,4],false),(3233857728,3,[0,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, ac true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := cP 4 [268566576]
def s15_t : bA := (s15_C.map (bJ true s15_Z),[],[[]],[5,11,12,13,14,19,21,23],[4,9,10,17,22,29,30,31])
set_option maxRecDepth 100000 in
theorem s15_tp : bj true s15_R s15_T s15_t := bc (aT s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,2048,4096,8192,16384,524288,2097152,8388608]
def s15_QM : List Nat := [16,512,1024,131072,4194304,536870912,1073741824,2147483648]
def s15_C16 := ag s15_t.cuts
def s15_K16 := ag (s15_t.kws.map aP)
theorem s15_cfg : bf true s15_R s15_T s15_E s15_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s15_PM s15_QM s15_C16 s15_K16 := aR s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s15_P_5 : List (List Nat) := [[1,0,2,3]]
def s15_d_5 : List (List Nat) := az s15_W 1 [4399365]
theorem s15_l_5 : ae true s15_T 5 s15_d_5 := ap (nl := 0) (nx := []) (aA s15_P_5 4 [12816]) s15_cfg (aD true s15_T 4) rfl rfl (by decide +kernel)
theorem s15_L : bV true s15_R s15_T 6 := aJ s15_B s15_l_5 (by decide +kernel)
def s16_T : Nat := 792082670686178046
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s16_B : aC s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List bd := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, ac true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := cP 0 []
def s16_t : bA := (s16_C.map (bJ true s16_Z),[],[[]],[2,4,11],[0,8,10,13,14])
set_option maxRecDepth 100000 in
theorem s16_tp : bj true s16_R s16_T s16_t := bc (aT s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,16,2048]
def s16_QM : List Nat := [1,256,1024,8192,16384]
def s16_C16 := ag s16_t.cuts
def s16_K16 := ag (s16_t.kws.map aP)
theorem s16_cfg : bf true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := aR s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := az s16_W 1 [205060]
theorem s16_l_3 : ae true s16_T 3 s16_d_3 := ap (nl := 0) (nx := []) (aA s16_P_3 0 []) s16_cfg (aD true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : bV true s16_R s16_T 4 := aJ s16_B s16_l_3 (by decide +kernel)
def stop_T : Nat := 5623568772497075436
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,1,17),(5,2,34)]
theorem stop_B : aC stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : ac true stop_R stop_T (18374966859414961920,8,[1,0,2,4,5],false) := ak (w := 8) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_1 : ac true stop_R stop_T (14757395258967641292,7,[5,2,4,0,3],true) := ak (w := 2) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_2 : ac true stop_R stop_T (71777214294589695,7,[0,4,1,2,5],false) := ak (w := 0) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_3 : ac true stop_R stop_T (1085102592571150095,7,[0,3,1,4,5],false) := ak (w := 0) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_4 : ac true stop_R stop_T (17361641481138401520,7,[3,1,0,4,5],false) := ak (w := 4) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_5 : ac true stop_R stop_T (18446744069414584320,6,[3,1,0,4,2],false) := ak (w := 32) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_6 : ac true stop_R stop_T (3674993371882992384,6,[0,2,4,5],false) := ak (w := 8) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_7 : ac true stop_R stop_T (12249977906276641280,6,[1,2,4,5],false) := ak (w := 9) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_8 : ac true stop_R stop_T (13889313184910721216,5,[5,4,0,3],true) := ak (w := 6) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_9 : ac true stop_R stop_T (1085102592318504960,4,[0,3,1,4],false) := ak (w := 32) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_10 : ac true stop_R stop_T (47851476196393130,4,[4,1,2,5],false) := ak (w := 1) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_11 : ac true stop_R stop_T (2449995581255328256,5,[2,4,5],false) := ak (w := 9) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_12 : ac true stop_R stop_T (17293822573129236480,3,[1,0,5],false) := ak (w := 28) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_13 : ac true stop_R stop_T (9838263503687778304,3,[3,4,2],false) := ak (w := 35) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_14 : ac true stop_R stop_T (18374686479671623680,3,[1,0,2],false) := ak (w := 56) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_15 : ac true stop_R stop_T (11038065953290,3,[3,1,5],false) := ak (w := 1) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_16 : ac true stop_R stop_T (13889101254044418048,3,[3,0,5],false) := ak (w := 22) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_17 : ac true stop_R stop_T (2459565875921944576,3,[3,4,2],false) := ak (w := 33) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_18 : ac true stop_R stop_T (37529424241186,3,[3,2,5],false) := ak (w := 1) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_19 : ac true stop_R stop_T (3377751260921868,3,[5,4,0],true) := ak (w := 2) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_20 : ac true stop_R stop_T (983055,3,[0,1,4],false) := ak (w := 0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_21 : ac true stop_R stop_T (17294086451893370880,3,[1,0,4],false) := ak (w := 44) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_22 : ac true stop_R stop_T (14757170078986272768,3,[3,0,2],false) := ak (w := 50) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List bd := [(18374966859414961920,8,[1,0,2,4,5],false),(14757395258967641292,7,[5,2,4,0,3],true),(71777214294589695,7,[0,4,1,2,5],false),(1085102592571150095,7,[0,3,1,4,5],false),(17361641481138401520,7,[3,1,0,4,5],false),(18446744069414584320,6,[3,1,0,4,2],false),(3674993371882992384,6,[0,2,4,5],false),(12249977906276641280,6,[1,2,4,5],false),(13889313184910721216,5,[5,4,0,3],true),(1085102592318504960,4,[0,3,1,4],false),(47851476196393130,4,[4,1,2,5],false),(2449995581255328256,5,[2,4,5],false),(17293822573129236480,3,[1,0,5],false),(9838263503687778304,3,[3,4,2],false),(18374686479671623680,3,[1,0,2],false),(11038065953290,3,[3,1,5],false),(13889101254044418048,3,[3,0,5],false),(2459565875921944576,3,[3,4,2],false),(37529424241186,3,[3,2,5],false),(3377751260921868,3,[5,4,0],true),(983055,3,[0,1,4],false),(17294086451893370880,3,[1,0,4],false),(14757170078986272768,3,[3,0,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, ac true stop_R stop_T s := by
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := cP 145 [0x610d00410f00b0,0xb00510800e00210c,0x500310300012131,4794979085647936,0x101b02001b02031b,0x1011b02121b00202,72087281121370544,0xb03012132b01031b,0x2132b04331302021,0x302120320140302,5069917120639251,0x1203201104201403,0x430140411120100,0x3110043310043010,0xa03231403111704,0x431213270212140,0x3020014041132227,0x3202404231402001,0x421120432100502,0x2021011054232324,0x2405223102103121,0x2120211120512320,0x3320000032213040,0x1004123222705224,0x322100100110320,0x252231031042010,0x5124202403111206,0x300311130311160,0x4041212064253221,0x3132703211002021,0x2200320310210421,0x54232320052243,0x3222304231003231,0x2240521433200502,0x4031043130054220,0x5324232404221006,72640356678701600,0x4021312052143220,0x5012104005322022,0x541323200742532,0x2053242320042110,0x5314122205413122,0x320310542320210,0x1010030022062231,0x6423232103003221,0x1430200541320210,0x2021050031123043,0x6325422103005103,0x1311230531423200,0x64252331030043,0x1002206423233103,0x400542322200522,0x1040074232350121,0x3132607325425012,0x642323203300421,0x1030063242321030,0x5203103004314302,0x541540310300521,0x2230065131042230,0x3104233006533104,0x1320300102130653,0x1053142230061032,0x4222003213202006,0x1220532422200531,0x4252231030051342,0x3006423223103006,0x323300653410322,0x54132220065341,69288450]
def stop_t : bA := (stop_C.map (bJ true stop_Z),[],[[]],[2,3,5,6,7,11,13,14,15,17,19,21,23,25,26,29,30,31,41,42,43,45,46,47,49,51,57,58,59,62],[1,4,8,9,12,16,18,22,24,28,33,34,35,37,38,39,40,44,48,50,53,54,55,56,60,61,63])
set_option maxRecDepth 100000 in
theorem stop_tp : bj true stop_R stop_T stop_t := bc (aT stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,32,64,128,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,67108864,536870912,1073741824,2147483648,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,562949953421312,2251799813685248,144115188075855872,288230376151711744,576460752303423488,4611686018427387904]
def stop_QM : List Nat := [2,16,256,512,4096,65536,262144,4194304,16777216,268435456,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,1099511627776,17592186044416,281474976710656,1125899906842624,9007199254740992,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := ag stop_t.cuts
def stop_K16 := ag (stop_t.kws.map aP)
theorem stop_cfg : bf true stop_R stop_T stop_E stop_t 145 145 134217727 30 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,8]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) stop_PM stop_QM stop_C16 stop_K16 := aR stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xffff00000000,0xffffffffffff0000,0xaaaaaaaa00000000,0xa0a0a0a0a0a0a0a,0xaaaa0000aaaaaaaa,0xffff000000000000,4294901760,0x5500ff005500ff00],[0xaaaa0000aaaa,2863311530,0x5f5f00005f5f0000,0xecececececececec,0xeeeecccceeeecccc,0xf0f0f0f000000000,0xff00ff00ff000000,0xf0f0fffff0f0f0f0,0xf0f00000f0f0f0f0,0xf0f00000f0f0000,0xaaaaaaaaaaaa0000,0xfffff0f0fffff0f0,0x5555ffff00000000,0xf0f00000f0f00000,0xf0f0f0f00000000,0xeeeeeeeecccccccc],[0xf0f0ffff00000000,0xf0f00000f0f0,0x4444cccc4444cccc,0xff000000ff00,4042322160,0xff00ff0000000000,0xff00ff0055005500,0xfffffffff0f0f0f0,0xf0f0f0f00000f0f0,0xffaaff00ffaaff00,0xffffa0a0ffffa0a0,0xa0a0ffff00000000,0xaaff0000aaff0000,0xffffffff5f5f0000,0xaaaaa0a0aaaaa0a0,0xaaaa000000000000],[0x4444444444444444,0xffffffff0000,0x44444444cccccccc,0xff000000ff000000,0x5500ff0055005500,0xffffffff0f0f0000,0xaaffaaff00000000,4278255360,0xa0a0aaaaa0a0a0a0,0xaa00aa00aa00aa00,0xa0a00000a0a0a0a,0xfcfcfcfcfcfcfcfc,0xf0f0f0f0fffff0f0,0x5f5f5f5f00000000,0xa0a0ffffa0a0a0a0,0xffff0000ffffaaaa],[0xaaaa0000ffff0000,0xffffccccffffcccc,0x5555ffff55550000,0xffffffffcccccccc,0x5555000055550000,0xffffffffaaaa0000,0x8888888888888888,0x3333000033330000,0x3333333300000000,0x5555ffffffff0000,0xa0a00000a0a0a0a0,0xffff5500ffff5500,0xff00ff00ff0000,0xffff0f0fffff0000,0xaaaa0a0aaaaa0a0a,0xaaaa00000000],[0x55550000ffff0000,0xa0a0aaaaa0a0aaaa,0xffffaaaaffffaaaa,0xffff5555ffff0000,0xaaaaffff00000000,0xf5f50000f5f50000,0xa0a0a0a0aaaaaaaa,0xaaaa00aaaaaa00aa,0x3030303030303030,0xeeee0000eeee,0xaaaaaaaaa0a0a0a0,0xf5f5fffff0f0f0f0,0xaaaaaaaa0000aaaa,0xcc00cc00cc00cc00,0xf0f0000ffff0000,0x5555555500000000],[0xffff0000cccc,0xffff000055550000,0xffaaff00ffaaffaa,0xa0a0a0aaaaaaaaa,0x2222222222222222,0xf000f000f000f00,0xaaaaeeeeaaaaeeee,0xffff0000ffffff00,0xffffffffa0a0a0a0,0xeeee0000eeee0000,0xffffaaaaffff0000,0xcccc0000cccc,0xeeeeeeee00000000,0x5500550055005500,0xcccc0000cccc0000,0xa0aaaaa0a0a0a0a],[0xf0fffff00000000,0xeeeeeeeeeeeeeeee,0xaaaaaaaaaaaa,0xffff00ff00000000,0xa0affff0a0a0a0a,0xf5f5f5f500000000,0xcccccccc00000000,0xaaaa2222aaaa2222,0xf000f000f000f000,4244438268,0xa0a0a0a0ffffa0a0,0x5500ff00ff00ff00,0xffffffff55005500,0xffff0a0affff0a0a,0xcc00ff00cc00ff00,0xaaaa0202aaaa0202],[0xffff0f00ffff0f00,0xff00ff00cc00cc00,0xffffff00ffff0000,0xaaff00ff00000000,0xecec0000ecec,0xffffffff0a0a0a0a,0xffff0000fffff0f0,0xaaaaaaaa00aa00aa,0xaaaaaaaa0a0a0000,0xa0aaaaa0a0aaaaa,0xaaaaaaaa0a0a0a0a,0xa0a0000aaaaaaaa,0xa8a8a8a8a8a8a8a8,0xa0a00000f0f0f0f0,0xbbbb0000bbbb0000,0xfcfc0000fcfc],[0xffff3030ffff3030,0xfffff0f0ffff0000,0xffffffff55550000,0x5f0aff005f0a5f0a,0xa0a0a0a000000000,0xa0a0a0a0aaaaa0a0,0xf0f00000ffff0000,0x4c4c4c4c4c4c4c4c,0xffffff00000000,0x33ff000033ff0000,0xffff555500000000,0xffff0000f0f0,0xa0a00000a0a00000,0x5050f0f05050f0f0,2863267840,0xff0000ffff0000],[0xffffffffaaaaaaaa,3435973836,0xf5f5ffff00000000,0xf0fff0ff00000000,3974950124,0x5f5f5f5f5f5f0000,0xaaaaaaaa88888888,0xaaaaffffaaaaaaaa,0xf0ff0000f0ff0000,0x444444444444cccc,0x33ff33ff00000000,0xee00ee00ee00ee00,4008636142,0xffff000000ff0000,0xffff3333ffff0000,0xcfcf0000cfcf0000],[0xf0f05050f0f0f0f0,0xfcfcfcfc00000000,0xffff00000f0f0000,0x3300330033003300,0xaaaa0000aaaa2222,0xa0a0a0affff0a0a,0xcccceeeecccccccc,0xfafaf0f0fafaf0f0,0xeeeecccccccccccc,0xf0f0f0f0f0f0000,0xf0f0fafaf0f0f0f0,0xffffffff0000ff00,0xccccffff00000000,0xffff5f5fffff0000,0xf0f0000fffff0f0,0xccccffffcccccccc],[43690,0xffff0f0f00000000,0xa0a00000a0a0000,0xfff00000fff0000,0xa0aaa0aaa0aaa0aa,0xaaaa0a00aaaa0a00,0xeeffeeffcccccccc,0x5500ff00ffaaffaa,0xaaaa0000aaaa0a0a,0xffffffff30303030,0xfff0fff00000000,0xf0f0f0f0f0f00000,0xff00ff00ffaaffaa,0xaaaa0a0aaaaa0000,0xff00ff005f000000,0xaaaaaa00aaaa0000],[0xffff5f00ffff5f00,0x4444eeee4444cccc,0xeeffcccceeffcccc,0xf5f5fffff5f5f0f0,0x7777000077770000,0x4444ffff44444444,0xff00ff000000ff00,0xffffffff0000f0f0,0xafaf0000afaf0000,0xffffffff0a0a0000,0xffffffff33330000,0x8a8a8a8a8a8a8a8a,0x88888888aaaaaaaa,0xfffff000fffff000,0xa0a0a0aaaaa0a0a,0xffffffff0000aaaa],[0xcccc0000ffff0000,0xff00ff005f0000,0x4444ecec4444ecec,0x5f5f00005f5f0a0a,0xa0a00000a0a0f0f0,0x5500ff0055000000,0xf0f0f0fffff0000,0xaaaaffffaaaa0000,0xf0f00000f0f0a0a,0xe0e0e0e0e0e0e0e0,0x5555555555550000,0xf0f0f0f05050f0f0,0x5555aaaa5555aaaa,0xf0f0a0a0f0f0a0a0,0xf5f5f0f0fffff0f0,0x50505050f0f0f0f0],[0xffffcc00ffffcc00,4294954188,0xffffcccc00000000,0xffffffffff000000,0x5050505050505050,0xffaaff00ffaa0000,0xa0a0aaaaaaaaa0a0,0xececccccecececec,0xffffffffffffa0a0,0xa0a0ffffa0a0ecec,0xf0fffff0000f0f0,0xafaf0f0f00000000,0x5555ffffaaaa0000,0xaaaa00000000aaaa,0xe0e0e0e0e0e0e0e,0xf4f4f4f4f4f4f4f4],[0xb0b0b0b0b0b0b0b0,0xeeeeeeeeeeeecccc,0xa0affff00000000,0xffffffff5500ff00,0xafaf0f0faaaa0000,0xf0f0f0f0fafaf0f0,0x5555ffff4444cccc,0xf0f00000f0f0a0a0,0xf0f0a0a0f0f0a0a,0xcccc4444cccccccc,0xf5f5f0f0f5f5f0f0,0xa0a0f0f0a0a0f0f0,0xaa00aa0000000000,0x55555f5f00000000,0xf0f0f0f050505050,0xf5f5f5f5f0f0f0f0],[0xa0a0a0a0f0f0f0f0,0x3333ffff00000000,0xaaaa8888aaaa8888,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0xffffffff0f000f00,4294963440,0xaaaaaaaaffffaaaa,0xbbbbbbbb00000000,0xfcfc0000fcfc0000,0xffff0000cccc0000,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xffff0000fffffcfc,0xfcfc0000fcfcfcfc],[0xa0a0ececa0a0ecec,0xf0f0fffff0f0fcfc,0xa000ff00a000ff00,0xa0a0ffa0a0a0ffa0,0xa0a0a0a0ffa0ffa0,0x5f005f005f005f00,0x5500ffff00000000,0x5f5fffff00000000,0xafaa0f00afaa0f00,0x5555ffff5050f0f0,0xa0a0f0f00000f0f0,0xfffff0f000000000,0xcfcfcfcf00000000,0xfffffffff000f000,0xfffffffff0f00000,0xf5f0f5f0f5f0f5f0],[0xa0f0a0f0a0f0a0f0,0xa0a0a0a00000000,0xf0f0f0f0fafafafa,0xcccccccc0000cccc,0xffff0000ffffa0a0,0xffffff00ffff5500,0x44444444ecececec,0xa0a0a0a0a0a0000,0xffff0000ffffecec,0xecec0000ecececec,0xa8a80000a8a8,0x5f5f0000ffffaaaa,0xa0ffa0ff00000000,0x5f5fffff5050f0f0,0xf5f5fffffffff0f0,0x5500ff00ff0000],[0x5500ff005500dd00,0x5f00ff005f005f00,0x8888ffff88888888,0xf0f00000f0f03030,0xfffff0ffffff0000,0xf0fff0fff0ff0000,0xf000f00ffff0f00,0xffffa0a0ffffaaaa,0xecec0000ecec0000,0xecececec00000000,0x5f5f00000000,0xffff0000a0a0,0xaaaa0a0a00000000,0xaaaa2020aaaa2020,0xa0a00000aaaaaaaa,0xf0ff0f00f0ff0f0],[0xeeeeececeeeeecec,0xaaaa0000aaaaa0a0,0x5f00ff005f00ff00,0xcececccccececccc,0xcccccccceeeecccc,0x5454fcfc5454fcfc,0xaaaaffffaaaa,0x55555555aaaaaaaa,0xfafafafaf0f0f0f0,0xa0a0aaaa00000000,0x8888aaaa8888aaaa,0xaaaaeeeeaaaaaaaa,0xffff8888ffff8888,0xaa000000aa000000,0xffffaaaa00000000,0xffff333300000000],[0xffffccccffff0000,0x33330000ffff0000,0xf0f00000000,93823560581120,56294136348672,0xff0000000000,0xff000000ff00ff00,0xcccc00000000,0xcccc0000cccccccc,0x88888888f8f8f8f8,0xa0a0ffffa0a0f0f0,0xaaaaaaaaaaaaa0a0,0x4444c4c44444cccc,0x5f5f0000ff5fff00,0xecececececec,0x5f5f5f005f5f0000],[0x5f5f00005f5f5f00,0xa0ff0000a0ff0000,0x4e4e4e4e4c4c4c4c,0xf5f5ffffa0a0a0a0,0xa0a0ffffffffa0a0,0xf5f50000f5f5a0a0,0xf5f0fffff0f0f0f0,0xffaaff00ffaa5500,0x5f0aff005f0aff00,0xaa00aaaaaaaa,0xececeeeeecececec,0xffffaaaaffffa0a0,0xa0a0aaaaa0a0a8a8,0x5f5f5050fffff0f0,0x4444eeeecccccccc,0x5555aaaaffff0000],[0xf5f5000055550000,0x4400ff004400ff00,0xf5f5f5f5f5f50000,0xf0f0000afafaaaa,0xaaaa2222aaaa0000,0x5f5f000000000000,0xec00ec00ec00ec00,0xa0a00000ffff0000,0x5f5f5f5f4c4c4c4c,0xb3b3b3b3a0a0a0a0,0xffa0ffa0a0a0a0a0,0xb3b3a0a0b3b3a0a0,0xff00ff00ff005500,4294904330,0xffff00000a0a,0xff00ff005500ff00],[0xffaaff00aaaa0000,0xaaaa0000ffaaff00,0xf500ff00f500ff00,0xececccccececcccc,0xaaaaaaaa0000a0a0,0xffffffffaaff0000,0xbbbb3333aaaa0000,0x4444cccccccccccc,0xaaaaaaaa20202020,0xffff0fffffff0000,0xfff0fff0fff0000,0xa0aa0000a0aa0000,0x5f5f0000ffff0000,0xee00ee00cc00cc,0xeeee0000cccc,0xee00ee00cc00cc00],[0x54545454fcfcfcfc,0xa0aaa0aa00000000,0x44444c4c44444c4c,0xaaaa00aa00000000,0xaaaaaaaa02020202,0xf0f0ffff0000f0f0,0xcccccccccccc,0xa0a0a0a00000a0a,0x8888aaaa88888888,0xcc00ff00cc00cc00,0xfafaf0f0fafafafa,0x5050f0f050505050,0xaaaa2222aaaaaaaa,0xaaaa00aaaaaaaaaa,0x7777777700000000,0xeeee000000000000],[0xeeee00000000,0xffff4444ffff4444,0xfafa0000fafa0000,0xfafa0000fafa,0xfafafafa00000000,0xffff0a0a00000000,0xcececececececece,0xffff5050ffff5050,0xafafafaf00000000,0xaaff00000000,0xaaff000000000000,0x2222000022220000,0xaa00aaaaaaaaaa,0x55555555ffff0000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0a0a0a0a],[0xffffaaaaaaaa,0xf3f3f3f300000000,0xffffffffcc00cc00,0xffffffffcccc0000,0xf0f0f0f0fcfcfcfc,0xf0f0f0f030303030,0x3333333333330000,0xf0f000000000,0xa0a00000ffffa0a0,0x4400ff0044004400,0xf4f4fffff4f4f4f4,0xaa0aaa000a0a0000,0xeeeececeeeeecccc,0x4c4c0000ecececec,0x5f5f0000ffffecec,0x2aa02aa02aa02aa],[0xeeeeeecceeeecccc,0xe4e4e4e4e4e4ecec,0x5f5fffff5f5f0000,0x5500ff00ff000000,0x4c4c44444c4c4c4c,0x5500ff004400cc00,0xf5f5fffff4f4fcfc,0x5500ff00550000,0x5555aaaa55550000,0xa0a00000a0a0202,0x4c4ccccc4c4c4c4c,0xf5a0ff00f5a0f5a0,0xff0aff00ff0aff0a,0x4444eeee4444eeee,0xeeeeeeee0000eeee,0xf0f01010f0f0f0f0],[0xffffffffbbbb0000,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c,0x4444f4f44444f4f4,0xececffffcccccccc,0xa0a0ffff8080cccc,0xf0f0ffffa0a0a0a0,0xfcfcfcfcfcfc,0x5f5f13135f5f0000,0x5555555505050000,0xff00ff000f000000,0xff0fff000f0f0000,0xf0f0000ff0fff00,0xa0a00000a0a02020,0xaa00aa00aa000000,0xf0f0aaaafafa],[0xa000a000aaaaaaaa,0xa0a0aaaaaaaa,0xf0f0ff00fff0,0xff00f0f0fff0,3469659854,0x5f5fffff0a0a0a0a,0xcccceeffcccccccc,0xf0f0fafff0f0f0f0,0xf0f05000f0f0f0f0,0xeeffcccccccccccc,0x55ffffff00000000,0xffffffff22220000,0xf5f0fff0f5f0fff0,0x5500ff00ffaaff00,0xaaff00ff88cc00cc,0xaaff00ffaaff0000],[0xffaaff00ff00ff00,0xbaba3030baba3030,0xffaaff00eeaacc00,0xf0f0f0ff0f0f0f0,0xeeeeeeeeecececec,0x444444444c4c4c4c,0xaaaa0000fafaf0f0,0xf0f0f0f00000a0a0,0xafaf00000f0f0000,0x55ff0000ffff0000,0xaaff000000ff0000,0xffffa0a0ffff0000,0xffff0a0affff0000,0xffff5050fffff0f0,0xaa00ff000000ff00,0xbabababa30303030],[0xf0fffff0f0f0000,0xffffffffaaaaa0a0,0xaaaafafa0000f0f0,0xafafaaaa0f0f0000,0xf000f00afaaafaa,0xf00ffff00000000,0xf00ffff0f000f00,0xf0f0fafa00000000,0xf0f0ffff30303030,0xcc00cc00fcf0fcf0,0x33ff33ff33ff0000,0xa000a00aaaaaaaa,0xa0a00000aaaa0a0a,0xa0a0aaaa0000aaaa,0xaaaa00000a0a0a0a,0xcc00ff00ff00ff00],[0xf0f0fffffffff0f0,0xf0f000000000f0f0,0xa0a0a0a0a0a00000,0xf5f5f5f5f5f5f0f0,0xa0a0a0a0a0a0f0f0,0xaa00aa000000aa00,0xaaaa5555aaaaaaaa,0xf0f0f3f3f0f0f0f0,0xf0f0c0c0f0f0f0f0,0xf0f0fff0f0f0f0f0,0xf0f000f0f0f0f0f0,0xf500ff00f500f500,0xaa000000aa00aa00,0xf5f0fff0f5f0f5f0,0xa0f000f0a0f0a0f0,0xaaaa8888aaaaaaaa],[0xaaaa0a0aaaaaaaaa,0xaaaaa0a0aaaaaaaa,0x1111ffff00000000,0xffff111100000000,0xffffeeeeffff0000,0x11110000ffff0000,0xffff0000ffffeeee,0xffff000011110000,0x4444ffff00000000,0xffffffff44444444,0xffffa0a000000000,0xffff0000a0a00000,0x5f5f4c4c5f5f4c4c,0xffff0000f0f00000,0xffa0a0a0ffa0a0a0,0xffffa0a0a0a0a0a0],[0xa0a0a0a00000a0a0,4210752250,0xf5f500000000,0xf5f5000000000000,0xffff00000a0a0000,0xfffff5f5ffff0000,0xa0a0000ffff0000,0xff0a0a0aff0a0a0a,0xa0aff0a0a0aff0a,0xff0aff0a0a0a0a0a,0xa0a0a0aff0aff0a,0xffff0a0a0a0a0a0a,0xff00ff00ff00,0x5050ffff00000000,0xffffffff50505050,0xffff550000000000],[0xffff000055000000,0xffff00005500,0xffffaaffffff0000,0x55000000ffff0000,0xaaaaaa00aaaaaa,0xa8a80000a8a80000,0xaaaa000088880000,0xaaaa000000aa0000,4294945450,0xa0a00000a0a0,0xf0f0fafaf0f0fafa,0xa0a00000a0a,0xf0f05050f0f05050,0xaaaa00008888,0xa0aa0000a0aa,0xaaaa000000aa],[0xeeee0000cccc0000,0x55005500ff00ff00,0xffff0000aaaa0000,0xcccccccceeeeeeee,0xffffffff0c0c0c0c,0xcc00ffff00000000,0xffffffff0000cccc,0xffff0000ffffcccc,0xffff000033330000,0xfffff0f0f0f0,0x5f5f000055550000,0xaa000000aaaaaaaa,0xaaaa0000aaaaaa00,0xffffaaaaaaaaaaaa,0x5555000000000000,0xcccc000000000000],[0xffffcccccccccccc,0x3333000000000000,0xf0f0000000000000,0xfffff0f0f0f0f0f0,0xf0f0f0f0f0f0,0xf0f000000000000,0xcccccccccccc0000,0xccccccccffffcccc,0xa0f500ffa0f5f0f0,0x4e4eeeee4e4e4e4e,0x5c5c0000fcfcfcfc,0x5f5f0000fffffcfc,2694900972,0x4e4e4e4e4e4e4c4c,0xa0affffffff0a0a,0xf0f0fefff0f0fcfc],[0x5f0a55005f0a5f0a,0xeeffccff4444cccc,0xf5f5fffffafaf0f0,0xf4f4fefef4f4fcfc,0xb0b01010b0b03030,0x4400ee004400cc00,0x5f5faaaa5f5f0a0a,0xf4f4fefefcfcfcfc,0xf5f5fafafffff0f0,0x5f5f55550a0a0a0a,0x5500ff00ff005500,0xa0aaaaaaaaa0a0a,0xee00ee00ee00cccc,0xa0a0ffffaaaaa0a0,0xa0a0000aaaa0a0a,0xa0a0aaaaffffa0a0],[0x5a5af0f05a5a5a5a,0xa0aaa0a0a0a0a0a,0xe0e0e0effff0e0e,0xe0effff0e0e0e0e,0xff00ff00ee000000,0xf0f0f0f01010f0f0,0xe0e00000f0f0f0f0,0xf0f0f0f00000e0e0,0xff00ff00ff001100,0xff00ee00ff000000,0xe0e0f0f00000f0f0,0xf0f00000f0f0e0e0,0xee00ee00eeeeee,0xe0e0e0eeeee0e0e,0x4444eeee44444444,0xe0eeeee0e0e0e0e],[0xf4f4f4f40000f4f4,0xf4f40000f4f4f4f4,0xb0b0b0b0ffffb0b0,0xb0b0ffffb0b0b0b0,0xf4f4fffff0f0f0f0,0x4444ffff4444f4f4,0xbbbb0b0bbbbb0000,0xb0b0b0b0bbbbb0b0,0xf4f4f4f44444f4f4,0xb0b00000b0b0b0b0,0xb0b0bbbbb0b0b0b0,0xf4f44444f4f4f4f4,0xf0f0a0a0ffffa0a0,0xfffffffffffff0f0,0xa0a0a0a0fffff0f0,0xffffec00ffffec00],[0xffffa0ffffff0000,0xa0ffa0ffa0ff0000,0x5f005f00ffff5f00,0x5f5f00004c4c,0xffffffa0ffffa0a0,0xffffa0a0ffffffa0,0xff00ff00ff00a000,0xff5fff005f5f0000,0x4e4e4c4c4e4e4c4c,0x5f5f5f5f00000a0a,0x5f5f0a0a5f5f0000,0xf5f5a0a0ffffa0a0,0xa0a0a0a0ffffecec,0x5f005f0000005f00,0xececffffecececec,0xf0f0a0affff0a0a],[0xf5f50000f5f5f0f0,0xf0fffff0a0a0a0a,0xf5f5f5f50000f0f0,0xffff0a0a55550000,0xffff0a0a00ff000a,0xffff00ff0a0a000a,0xf5f5f5f50000a0a0,0x5f5f0a0affff0a0a,0xa0a0a0affffcece,0xa0affff0a0acece,0xff0a0a0a00000000,0xf5f0f5f00000f5f0,0xf5f00000f5f0f5f0,0xa0f0a0f0ffffa0f0,0xa0f0ffffa0f0a0f0,0xffffffff0f0f0500],[0xf0f0faff00000000,0xf0f0f0f0fffff5f0,0xf0f0f0f00000a0f0,0xecfcccccecfccccc,0xcecfcccccecfcccc,0xffffffff0a0f0000,0xf5f0ffff00000000,0xcccccccceeffcccc,0xf0f0f0f0fafff0f0,0xf0f0f0f05000f0f0,0xa0f00000f0f0f0f0,0xafff0f0faaff0000,0xf0f0ffff50005500,0xf0f0fffff0f0f5f0,0xf0f00000f0f0a0f0,0xeeff0000cccc0000],[0xeeff0000cccc,0xecfcecfccccccccc,0xcecfcecfcccccccc,0xffff0a0fffff0000,0xf5f0f0f0fffff0f0,0xa0f0f0f00000f0f0,0xafffaaff0f0f0000,0xa0f0aaff00000000,0xaaffaaff0a0f0000,0xf5f0ffff55005500,0xaaff0a0faaff0000,0xa0f0a0f0aaffa0f0,0xf5f0f5f05500f5f0,0xa0f0aaffa0f0a0f0,0xf5f05500f5f0f5f0,0x4e4ecccc4e4ecccc],[0x4444cccceeeecccc,0xeeeecccc4444cccc,0x44444444eeeecccc,0x5a5af0f05a5af0f0,0xf5a0ff00f5a0ff00,0xf5f5fffff5f50000,0xffaaff005500ff00,0xa0a0aaa0a0a0aaa0,0xeeffccffcccccccc,0x5500ff00ffffff00,0x5454fcfcfcfcfcfc,0xffffaaaa0000,0xa8a80000fcfcfcfc,0x5555aaaa00000000,0xaaaa0000fefefcfc,0xa0a00000b0b03030],[0x5555ffff05050000,0x55550f0f55550000,0xf0f0fffff0f0a0a0,0xf0fffff0f0f0a0a,0xf0f0aaaaf0f0a0a0,0xf0faaaa0f0f0a0a,0xf0f05a5af0f05a5a,0xffff55550000aaaa,0xaaaaffff0000,0xf5f5f0f00000f0f0,0xa0a0f0f0fffff0f0,0xaaaaffff0a0a0000,0xf5f5ffff55550000,0xa0a0f0f0aaaaf0f0,0xf5f5f0f05555f0f0,0x4e4e4e4ecccccccc],[0xeeee4444cccccccc,0xf0f0fefef0f0fcfc,0xeeee0000cccccccc,0x5a5a5a5af0f0f0f0,0x5f5f0a0affff0000,0x5f5f5f5fffff0000,0x5f550f00ffff0f00,0xaaaa000055550000,0xff33ff0077335500,0xcc00ff00eeaaffaa,0xf5f50000f0f0f0f0,0xa0a0fffff0f0f0f0,0xafaf0f0fffff0000,0xaaaa0a0affff0000,0xa0a0aaaaf0f0f0f0,0xf5f55555f0f0f0f0],[0x5700ff005700ff00,0xa8a8ffff00000000,0xa8a80000a8a8a8a8,0xf0f00000fcfcfcfc,0xf0f0fcfc0000fcfc,0xa8a80000aaaaaaaa,0xaaaa0202aaaaaaaa,0xaaaa0000aaaaa8a8,0xaaaa020202020202,0x5454fcfc54545454,0x8a8a00008a8a8a8a,0xf0f03030ffff3030,0xaaaa2020aaaaaaaa,0x8a8a0000aaaaaaaa,0xaaaa0000aaaa8a8a,0xbaba3030babababa],[0x33ff030f33ff0000,0xf0f00000f0f0fcfc,0xf0f0fffff0f03030,0x5500ff007700ff00,0xf0f05050f0f07070,0xaaaa0a0a88880808,0xaaaaa000aaaaaaaa,0xaaaa0000aaaa0aaa,0xaaaa0aaaaaaa0000,0xa0aaffff00000000,0xffff5f55ffff0000,0xa0aa0000ffff0000,0xa0aaa0aaa0aa0000,0xa0aaa0aa0000a0aa,0xa0aa0000a0aaa0aa,0xaaaa0a00aaaaaaaa],[0xa0aa0000aaaaaaaa,0xaaaa0000aaaaa0aa,0xaaaaa0aaaaaa0000,0xafaa0f00afaaafaa,0xa0aa0a00a0aa0a0,0xa0aaaaa0000a0a0,0xf0f00000fffff0f0,0xa0a00a0aa0a00a0a,0xf0f00f0f00000000,0xa0a0000aaaaa0a0,0xaaaaa0a0ffaaffa0,0x55555f5f55550000,0xa0a0aaaa00000a0a,0xc0c0cccc00000c0c,0xeeeecececccccccc,0xff00ff005500f500],[0xaaaa0a0a00aa000a,0xff00ff005f005500,0xa0a0aaaa00a000aa,0x44444444c4c4cccc,0xaaaa0000fafa0000,0x4c4c4444cccccccc,0xf500ff0055005500,0xa0aaaaaa00aa00aa,0xa0a0a0aa0a0a0a0,0xa0a0a0a00a0a0a0a,0xaa000000aa0a0a0a,0xffaaff00ffaaff0a,0x5500ff005500f500,0xaaaa00aa0a0a000a,0xffff5f00ffff5500,0xa0ff0000aaff0000],[0xa0a0ffa0aaaaffaa,0xaaaafafa00000000,0xececccecececccec,0xeeeecceecccccccc,0x5555aaaaaaaaaaaa,0x3333cccccccccccc,0xf0ff0f0f0f0f0f0,0xececececeeeeecec,0x4c4c4c4c44444c4c,0x5f005f0055005f00,0xf0f05555f0f0f0f0,0xf0f0aaaaf0f0f0f0,0xaaaaf0f0aaaaaaaa,0xe0e0c0c0e0e0e0e0,0xe0e0c0c0e0e0e0e,0xdd00ff00dd00dd00],[0xffa0ff00ffa0ffa0,0xcccc3333cccccccc,0xf0f03333f0f0f0f0,0xf0f00f0ff0f0f0f0,0xffff888800000000,0x777700000000,0x7777000000000000,0x8888ffff00000000,0xffff000088880000,0xffff00008888,0xffff7777ffff0000,0x88880000ffff0000,0xf8f88888f8f88888,0x7777707077777070,0x8888f8f88888f8f8,0x8f8f88888f8f8888],[0xf8f8f8f888888888,0x7777777770707070,0x8f8f8f8f88888888,0xffff888888888888,0x7777777777770000,0x88888888ffff8888,0xe0e00000e0e00000,0x1010f0f01010f0f0,0xffffffffeeee0000,4008574976,0xe0e00000e0e0,0xf0f01010f0f01010,0xffffffff0000eeee,61166,0xe0e0e0e000000000,0x10101010f0f0f0f0],[0xf0f0f0f010101010,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xe0e0e0eeeeeeeee,0xeeeeeeee0e0e0e0e,0xeeeeeeeeeeee,0xeeeeeeeeeeee0000,0xeeee0000eeeeeeee,0xffff444400000000,0xbbbb00000000,0xbbbb000000000000,0xffff000044440000,0xffff00004444,0xffffbbbbffff0000,0x44440000ffff0000,0xf4f44444f4f44444],[0xbbbbb0b0bbbbb0b0,0x4f4f44444f4f4444,0xf4f4f4f444444444,0xbbbbbbbbb0b0b0b0,0x44444444f4f4f4f4,0x4f4f4f4f44444444,0xffff444444444444,0xbbbbbbbbbbbb0000,0x44444444ffff4444,0xffffffff5f005f00,0xffffececffffecec,0x5f0000005f00,4294942880,1600061440,0xfafa000000000000,0x505ffff00000000],[0xfafa00000000,0xffff050500000000,0xfffffafaffff0000,0x5050000ffff0000,0xffff0000fffffafa,0xffff000005050000,0xfafafafafafa,0xfafafafafafa0000,0xfafafafa0000fafa,0xfafa0000fafafafa,0xcece0000cece0000,0xcece0000cece,0xcececece00000000,0xfffff500fffff500,0xaff00000aff0000,0xfffffffff500f500],[0xaff0aff00000000,0xffffffffffff0a0a,0xfffffffff5f50000,4126474240,0xffff505000000000,0xafaf00000000,0xafaf000000000000,0xffffffffafaf0000,0xffff000050500000,0xffff00005050,0xffffafafffff0000,0x50500000ffff0000,0xffff505050505050,0xafafafafafaf0000,0x50505050ffff5050,0x5050ffff50505050],[0xf0f05000f0f05000,0xfffff5f0fffff5f0,0xa0f00000a0f0,0xf0f05000f0f0500,0xffffffffffff5500,4294923520,0xa0f00000a0f00000,0xfafff0f0fafff0f0,0xa0f00000a0f0000,0x5000f0f05000f0f0,2868838400,0xf0f0f0f050005000,0xf0f0f0f05000500,0xa0f0a0f000000000,0xfafffafff0f0f0f0,0xa0f0a0f00000000],[0x50005000f0f0f0f0,0xf5f05500f5f05500,0xaaffa0f0aaffa0f0,0x5500f5f05500f5f0,0x5f0f55005f0f5500,0xf5f0f5f055005500,0xaaffaaffa0f0a0f0,0x55005500f5f0f5f0,0x5f0f5f0f55005500,0xffff550055005500,0xaaffaaffaaff0000,0x55005500ffff5500,0x5500ffff55005500,0xdd00ff00dd00ff00,0xddddffff00000000,0xffffffffa0a00000],[0xffffffff5050f0f0,0xeecccccceecccccc,0xffffffffaa000000,0xddccffccddccffcc,0xddddffffcccccccc,0x8a8a00008a8a0000,0x88880000aaaa0000,0xfaaaf000faaaf000,0xaaa00000aaa0000,0x5555f0f05555f0f0,0xaaaaf0f0aaaaf0f0,0xfafaf0f0aaaa0000,0xa0a0000aaaa0000,0xaaaa0000a0a00000,0xaaaa00000a0a0000,0xa0a00000aaaa0000],[0xaa0000aaaa0000,0xf0faaaa0f0faaaa,0xf0f0aaaaf0f0aaaa,0xf0f0a0affffaaaa,0xffffaaaaf0f0a0a0,0xffffaaaa0f0f0a0a,0xf0f0a0a0ffffaaaa,0xffffaaaa0000aaaa,0xcc00ee00cc00ee00,0xccccececccccecec,0xf0f0f0f00000a0a,0xfcfc5454fcfc5454,0x3030baba3030baba,0x8a8a00008a8a,0xffff5555cccc4444,0x3333bbbb0000aaaa],[0x88880000aaaa,0xf000faaaf000faaa,0xaaa00000aaa,0xf00afaa0f00afaa,0xf0f0fafa0000aaaa,0xa0a0000aaaa,0xaaaa0000a0a0,0xffff5555f0f05050,0xaaaaf0f0fafa,0xaaaa00000a0a,0xf0fafaf0000aaaa,0xa0a00000aaaa,0xff00ffaa0000aaaa,730144484010,0xaaaaff00ffaa,0xf0f0f0f050500000],[0xf0f0f0f05050000,0xff00ff0055000000,0xa0a0f0f000000000,0xfafafffff0f0f0f0,0xa0a0f0f00000000,0x50500000f0f0f0f0,0xf5f5f0f055550000,0xaaaaffffa0a0f0f0,0x55550000f5f5f0f0,0x5f5f0f0f55550000,0xe0e0e0e0c0c0c0c,0xececececcccccccc,0xcececececccccccc,0xf5f50000ffff0000,0xeecceecccccccccc,0xffffaa00ffff0000],[0xffff5500ffffff00,0xa8a8a8a800000000,0x8a8a8a8a00000000,0xaaaa888800000000,0x55554444ffffcccc,0xbbbbaaaa33330000,0x8888aaaa00000000,0xfaaafaaaf000f000,0xaaa0aaa00000000,0xafaaafaa0f000f00,0xfafaaaaaf0f00000,0xa0aaaaa00000000,0xaaaaa0a000000000,0x55555050fffff0f0,0x55555555f0f0f0f0,0xaaaaaaaaf0f0f0f0],[0xffaaaaaaff000000,0xaaaaaa00000000,0xaaaaffaa0000ff00,0xaaaaaaaaffff0000,0xf0fffff0a0aaaaa,0xfffff0f0aaaaa0a0,0xffff0f0faaaa0a0a,0xf0f0ffffa0a0aaaa,0xf0f0f0faaaaaaaa,0xf0f0f0f0aaaaaaaa,0xffff0000aaaaaaaa,0xfcfcfcfc54545454,0x30303030babababa,0xffffcccc55554444,0x33330000bbbbaaaa,0xf000f000faaafaaa],[0xf0f00000fafaaaaa,0xfffff0f055555050,0xff000000ffaaaaaa,0xff00aaaaffaa,0xf0f05050f0f00000,0xfffff5f5fffff0f0,0xa0a00000f0f0,0xf0f05050f0f0000,0xa0a00000f0f00000,0xfafaf0f0fffff0f0,0xa0a00000f0f0000,0x5050f0f00000f0f0,0xf5f55555f0f00000,0xaaaaa0a0fffff0f0,0x5555f5f50000f0f0,0x5f5f55550f0f0000],[0xffffc0c000000000,0xc0c0ffff00000000,0xffff0000c0c00000,0xffff0000c0c0,0xffff3f3fffff0000,0xc0c00000ffff0000,0xffffa8a8ffffa8a8,0x5757000057570000,0x5757575700000000,0x202aaaa0202aaaa,0xfcfc000000000000,0x303ffff00000000,0xfcfc00000000,0xffff030300000000,0x2020202aaaaaaaa,0xfffffcfcffff0000],[0x3030000ffff0000,0xffff000003030000,0xfcfcfc00fcfcfc,0xfcfc00fcfcfc00fc,0xfc00fcfcfcfcfc,0xfcfcfcfc00fc00fc,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0xffff0c0c00000000,0xf3f300000000,0xf3f3000000000000,0xc0cffff00000000,0xffff00000c0c0000,0xffff00000c0c,0xfffff3f3ffff0000,0xc0c0000ffff0000],[0xffff0c0c0c0c0c0c,0xf3f3f3f3f3f30000,0xc0c0c0cffff0c0c,0xc0cffff0c0c0c0c,0xffff8a8affff8a8a,0x7575000075750000,0x7575757500000000,0xffff303000000000,0xcfcf00000000,0x2020aaaa2020aaaa,0xcfcf000000000000,0x3030ffff00000000,0xffff000030300000,0xffff00003030,0x20202020aaaaaaaa,0xffffcfcfffff0000],[0x30300000ffff0000,0xff303030ff303030,0x3030ff303030ff30,0xff30ff3030303030,0x30303030ff30ff30,0xffff303030303030,0xcfcfcfcfcfcf0000,0x30303030ffff3030,0x3030ffff30303030,0xffffcc0000000000,57170309677056,0x33ff000000000000,0xffffffff33ff0000,0xffff0000cc000000,0xffff0000cc00,0xffff33ffffff0000],[0xcc000000ffff0000,0xfcf0cc00fcf0cc00,0x33ff30f033ff30f0,0xcc00fcf0cc00fcf0,0xcf0fcc00cf0fcc00,0xfcf0fcf0cc00cc00,0x33ff33ff30f030f0,0xcf0fcf0fcc00cc00,0xffffcc00cc00cc00,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0x3333cccc3333cccc,0x3333f0f03333f0f0,0xfcfcf0f0cccc0000,0x3333ffff3030f0f0,0xcccc0000fcfcf0f0],[0xcfcf0f0fcccc0000,0x3333ffff33330000,0xccccffffcccc0000,0x5555777700000000,0xfff0ccc0fff0ccc,0xf0fcccc0f0fcccc,0xf0f0c0cffffcccc,0xffffcccc0f0f0c0c,0xff00ccffffcccc,0xffffcccc00ff00cc,0xccccffffcccc,0xffffcccc0000cccc,37532287543978,0xaaaaaaaa00002222,0xf0f0fcfc0000cccc,0xffff3333f0f03030],[0xccccf0f0fcfc,0xf0fcfcf0000cccc,0x7777555500000000,0xaaaaaaaa22220000,0x22220000aaaaaaaa,0xf333f000f333f000,0xf3f3f0f033330000,0x33330000f3f3f0f0,0xff33ff0033330000,0x33330000ff33ff00,0x33333333cccccccc,0xfcfcccccf0f00000,0x33333030fffff0f0,0xccccfcfc0000f0f0,0xcfcfcccc0f0f0000,0x33333333f0f0f0f0],[0x33333333ffff0000,0xccccccccffff0000,0xa0a0a0a080808080,0xffffaaaaffff8888,0x5555000077770000,0xfff0fff0ccc0ccc,0xf0f0f0fcccccccc,0xffffff00cccccc,0xffff00ffcccc00cc,0xffffcccccccc,0xffff0000cccccccc,0xaaaa2222aaaa,0xf0f00000fcfccccc,0xfffff0f033333030,0xf0f0ccccfcfc,0xf0f0000cfcfcccc],[0xffff8888ffffaaaa,0x7777000055550000,0x2222aaaa0000aaaa,0xf333f333f000f000,0xf3f33333f0f00000,0x3333f3f30000f0f0,0xff333333ff000000,0x3333ff330000ff00,0xffff0aaaffff0aaa,0xf5550000f5550000,0xf555f55500000000,0xaaaaa000aaaaa000,0xfffff00000000000,0xfff00000000,0xa000aaaaa000aaaa,0xfff000000000000],[0xf000ffff00000000,0xaaaaaaaaa000a000,0xffff0000f0000000,0xffff0000f000,0xf0000000ffff0000,0xfffff000f000f000,0xf000f000fffff000,0xf000fffff000f000,0xffffa0aaffffa0aa,0x5f5500005f550000,2695536810,0x5f555f5500000000,0xffff0f0000000000,0xf0ff00000000,0xa00aaaa0a00aaaa,0xf0ff000000000000],[0xaaaaaaaa0a000a00,0xffff00000f000000,0xffff00000f00,0xf000000ffff0000,0xffff0f000f000f00,0xf5f5555500000000,0xaaaaaaaaa0a00000,0xfff0ff00f0f00000,0xf0f00000fff0ff00,0xf0f0fffff0f00000,0x55005f0055005f00,0xff00f0fffff0f0,0xfffff0f000ff00f0,0xf0f0fffff0f0,0xfffff0f00000f0f0,0xa0aaaaaaaaa],[0xaaaaaaaa00000a0a,0x2222020222220202,0xaa000a00aa000a00,2863270410,0x5555f5f500000000,0xff00fff00000f0f0,0xa000aa00a000aa00,2694884010,0x5f5f555500000000,0xcccccccc0c0c0000,0xfafaffffaaaaaaaa,0x5050555500000000,0xc0c0cccc00000000,0xc0c0000cccccccc,0xf000ff0000000000,0xf000000ff00ff00],[0xffff0a0affffaaaa,0xaaaaa0a0aaaa0000,0xfff0f0f0ff000000,0xf0f0fff00000ff00,0xf0f0f0f0ffff0000,0x555500005f5f0000,0xffffff00f0f0f0,0xffff00fff0f000f0,0xffff0000f0f0f0f0,0xaaaa0a0aaaaa,0xaaaaffffaaaafafa,0xaa00aa000a000a00,0xffffaaaaffff0a0a,0x55550000f5f50000,0xaaaaa0a0aaaa,0xff000000fff0f0f0],[0x5f005f0055005500,0x5555050555550000,0xa0aaaaa0000aaaa,0xff0f0f0fff000000,0xf0fff0f0000ff00,0xff55555500000000,0xaaaaaaaaaa000000,0xccffffffcccccccc,0xa0a000a0a0a000a0,0xa0a000a0a0a000a,2863268010,0x5555ff5500000000,0xaaaaaaaa0000aa00,0xffff00aaffffaaaa,0xff55000055550000,0xaa00aaaa0000aaaa],[0xa0a0a0a000a000a0,0xa0a0a0a000a000a,0xffffaaaaffff00aa,0x55550000ff550000,0xaaaaaa00aaaa,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0a0a0a0a,0xf5f5f0f0f0f0f0f0,0xa0a0f0f0f0f0f0f0,0xf0f0fcfcfcfcfcfc,0xf0f0303030303030,0xaaaa00aa00aa00aa,0xa0a0a0a0f0f0a0a0,0xa0a0a0a0f0f0a0a,0xa0a0f0f0a0a0a0a0,0xa0a0f0f0a0a0a0a],[0xf0f0f5f5f0f0f0f0,0xf0f0a0a0f0f0f0f0,0xeeeecccceeeeeeee,0x2222000022222222,0xf0f0fcfcf0f0f0f0,0xf0f03030f0f0f0f0,0xffffffff88888888,0xf500f500f500f500,0xcccceeeecccceeee,37529424241186,0xaa000000aa00,0xff005500ff005500,0x2222222200000000,0xffff0000aaaa,0xffffc0c0ffffc0c0,0x3f3f00003f3f0000],[0xffffffffc0c0c0c0,0x3f3f3f3f00000000,0xffff0c0cffff0c0c,0xf3f30000f3f30000,0xaaa0aaa0aaa0aaa,0xff00000000000000]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := az stop_W 1 [1259381972]
theorem stop_l_3 : ae true stop_T 3 stop_d_3 := ap (nl := 0) (nx := []) (aA stop_P_3 0 []) stop_cfg (aD true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := ag stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[145]]
def stop_d_4 : List (List Nat) := az stop_W 27 [0x9989d52a9f3d9985,0xb2a963d9953a9f3d,0xa2b52a963d2b9954,0x532a963d2b532a91,0x2b9fb9c5430bb9fb,0xd00d5cad51000d54,0x5321dad00d5217da,0x7fb00d5421dad00d,0xf20f54b217fb521,0x52119dad00d50941,0x1d10f7e509410a4d,0x962d5410a4d59549,0x543ead0a4d54b213,0xd1010d54bed10a4d,0x4d541099a4d54b91,0xced10a4d5395d10a,1803142831188]
theorem stop_l_4 : ae true stop_T 4 stop_d_4 := ap (nl := 1) (nx := stop_x_3) (aA stop_P_4 1 [0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := ag stop_d_4
theorem stop_n_4 : 27 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[2,32,1,11,3,58,106,145,151,153,161]]
def stop_d_5_0 : List (List Nat) := az stop_W 250 [0xd01d6327a1002e6,0x5139bb01d6421391,0x8e6432139030f64,0x32099d5a64318e10,0x24d64320ded0a64,0x327aa9024d6432a9,0x22e9964b321012e6,0x632102b03d64b321,0x1d799632102b130f,0x9643210230f64211,0x99803d645dd2109,0xb4c6426dd1099621,0x32105c03d6321195,0x7d659609421c7d66,0xd6473d211a66421c,0x5d11a66473d21013,0x68632a5d11a6642f,0x6cb32105c6321f3d,0x32128e66327a11a6,0x32e643238e48d664,0x2606deed643248d6,0x48e632102bb5d643,0x64321058e632102b,0x998b5d64fed21099,0x5d6420fd10996210,0x32a907dd632105cb,0x2b632a902b7dd64b,0x2a9f3d9964b32a90,0x9864358da9099643,0x2a9f3d9964b2a909,0x64b2a9099b3d64b3,0xa909964b2a9099aa,0x3a909989d64b358d,0x962a902b99b3d64b,0x902bb5d632a902b8,0x4d60932a902b632a,0x902b48e632a902b2,0xd632a9034d2b632a,0x991fd632a902bb3,0x542a909999d642a9,0xa91979964a909969,0x2fd6432099ded642,0x43daa90996432a90,0x99889646c2a90996,0x6432a99968e62a90,0x99b3d6432a963d99,0x63d99b3d642a9d1d,0x542a9063d99642a9,0xa9058e642a963d99,0xd64fed2a90996432,0xa9042e62a90998b5,0xe64e1d2a90996432,0xa91a99642a909952,0x99643d9a90996432,0xa90fd099642a9039,0x74c643204c99d642,0x32a963d4c632a919,0xa9d643263d699d64,0x32a905c896432a90,0xb5d6432a963d7dd6,0x32a9062e632a905c,0x72e6432a968d664,0x6478d211a66432a9,0xa82e66478d21013d,0xb63211a3fd664211,0x1b26a766fad32102,0x105c641b32092e64,0x86321f3d2b664b32,0xd69989d621f3d699,0x6631f3d689d531f3,0x2105c24d63211a2b,0x6996f1d32102fd63,0x647d2119766426a7,0x2b905c6432a2eb90,0x766964311a669643,0xe60911976696436a,0x4327688d64327692,0x10a9d6211976c5d6,0xd63da105c89643da,0x100bd2b632102ba9,0x6632100bd330f632,0x78e68d66a2d3211a,0x30d643210b2e6432,0x3211a68b634911a6,0x630d8b63d91068b6,0x8b63210b2e8b6310,0x43211a5c64210b2e,0xe1a664321a6430f6,0xb643288e1a543288,0x32105c8b643211af,0xbb1c6432122e5c6,0x9632119b2d896431,0x19b2d6436a023d2,0x63211939b2d6326a,0xb2d89643dac2e10,0xb643da10b2d63da1,0xb2d8b64210530f8,0xb064310bbb2d6421,0xe98d3b0642e998d3,0xd6321db391c642d2,0x7ddb06325d7ddbb6,0x5d7ddb5b632630fd,0xfd6432139730f632,0xb21db906432b904,0x906430b5b911d643,0xcad5b906440d0b5b,0x696430be9b90643,0x5b909c6964321db9,0xe7d645b9a3d3b064,0x46c5b90696435b90,0xb97fb643e9b90696,0x64221db907c6432,0x8db909c643e2e5b9,0xd642b90b9d9c642a,0x4fd9a645b909cc9,0x964321d0699a6432,0x90699a6435830f06,0x1bd64327fb9a643e,0x94510f2e643209a,0x1098e6430b104fd6,0x6090b512bd0640b5,0x51000d640b51000d,0x609cad5106b6090b,0xb1044d6430b17fb,0xc60940b10b9d6094,0x1a3d3b064cad5109,0xd6095176903e6cc5,0x317fb696cc3510e7,0x988d635103ae7d64,0x6095107e7d643506,0x10e7d6094a8d1069,0xbd63510e7d860935,0x10700d632930f103,0xd6510700d30d6d95,0xda8e625fd10700,0x6510700d6fd65107,0xd30d63d951000d,0x6325fd1000d63510,0xd6fd6351000da8e,0x425fd1000d635100,0x3bd6451000d6fd6,0x6094217fb63221d1,0x7fb3a5964217c7fb,0xfb6221d10700d621,0x327fbb8e643213e7,0xfb996423e217fb64,0xd64217fb5964217,0x30f088d63221d100,0x432b30f088d6432a,0xc8e6435088dc30f6,0x1733e71d643d8e10,0xd642111d751d642,0x730d8b65107d9d3,0x9c643a8d10c9d651,0x64217fb9c64321fb,0xfb9c6094a8d10c9d,0x9410b9de8e609421,0xd30f64321e9dfb60,0x32110df8e6432139,0x43e643213efbbc64,0x326a5bb4d64326a0,0xd6432e30f053e64,52783616]
theorem stop_l_5_0 : ae true stop_T 5 stop_d_5_0 := ap (nl := 27) (nx := stop_x_4) (aA stop_P_5 94 [0x23400f650970f01,0x390f7290f770360f,0x90f290f360f0470f,0xf20360f02590f04,0xf690f0620850f69,0x3590f0490f390f85,0x90f75800f52850f2,0x590f5210f4210f42,76353935975124836,0x90923890f8881534,0xf09a90f09d10f80,0xf6d90fd90fc90fb9,0x90fd10f1400f1e90,0xb40ff90ff90f8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := az stop_W 77 [0x3e9b64391d56a396,0x643209b57d643204,0x900d642f30f1063e,0x1900d6fd625fd101,0x96092119391c6510,0x9c4d860991d51193,0xd632e91000d63211,0x51195b6321195b72,0xd643da1062d647d2,0x139040f64310bbf9,0xd632134da1d86432,0xd107fd6321016d57,0x64321b6d33e6438d,0xe111d643107fd09e,0x4210f7d51d643273,0xf8b635104bd30d6,0x3210dad8b6351014,0x40f8b64210dad8b6,0xd6435340f0542102,0xbb1c609491d1010,0x6478d210c4d60941,0x540f8643210440f,0x8b643210640f6321,0x63210fb8b63510bb,0x962d596421062d8b,0x96421039f7e64213,0xb1c596491d1010d5,0x64391d139fb6410b,0xbb62d643139bb62d,0xd064310a4d864310,0x108fd1c64391d5ea,0xa4d643210740f643,0x323919e62d643510,0x2d6431398fd62d64,0xad03999642139996,0x4391dead010d642e,0xd64bed91d1010d6,0x1010d9964b210391,0xd6431039a4d6491d,0x310a4d5431010da4,0x9e1054329e103964,0xb64339e139fb6432,0x10bb1c6c3d32139f,0x6395d10bb1c6c3d3,0xa4d1c6321a3d01c,0x1c64310a4dbb6431,0x3b0bb1c64ced10bb,0x1c633d310bb1c641,0x1023d1c631a3d0bb,0x9643139bb840f643,0x3210fb651a3d3b03,75]
theorem stop_l_5_1 : ae true stop_T 5 stop_d_5_1 := ap (nl := 27) (nx := stop_x_4) (aA stop_P_5 35 [0xfd10f19193410a0f,0x93a0f3a0f2a0f2a0,0xf6a0f5a0f04a0f11,0xf8a0f7a0f7a0f4a0,0xf198a0f6a0f15a0,0xfaa0f9a0f9a0f3a,0xfba0fba0fba0faa,233]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : ae true stop_T 5 stop_d_5 := (ad stop_l_5_0 stop_l_5_1)
def stop_x_5 := ag stop_d_5
theorem stop_n_5 : 327 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[2,1,3,5,4,0,29,8,9,6,32,11,13,17,10,16],[58,18,73,286,83,55,21,78,61,28,244,91,50,62,25,33],[363,158,163,171,247,82,187,47,259,287,338,19,88,165,166,177],[31,190,99,199,204,207,212,230,261,273,283,290,24,336,51,105],[348,371,401,402,403,423,424,432]]
def stop_d_6_0 : List (List Nat) := az stop_W 250 [0xb8d87432e910b8d7,0x2f910b8d8742e910,0x57d743210dc1bd74,0x7a10dcba743210dc,0xfd74321002e0a732,0xf9109fd7432e9109,0xd6094251749e7432,0x82d1769745176901,0x6425173a01d70945,0x20ad11a642559e17,0x5bd643d90ad10643,0x43210940f643d910,0x26d10643210a40f6,0x643526d139643fa,0x9502d10643f926d1,0xd10642fa02d1064d,0x40f502d10642f902,0x642c40f02d1064b,0xd01d64202dd40f1,0x642511a01d642515,0xa1001d64d951001d,0x1d642513901d642f,0x69e1001d642f9100,0xd642e40f1001d642,0x32d1064f40f51001,0x9632fa32d1063d95,0xf932d10632532d13,0x63050f532d10632,0x150f1063269e32d1,0x632f91036d63232d,0x350f632250f1036d,0x743210450f643510,0x910d74325139550f,0x2d139bb743282d13,0xd743210650f64358,0x4db1d709451769b1,0x13910db1d7432174,0x6435139bbb1d7432,0x750f10643d96bd10,0xd06432850f106432,0x321950f0643d917b,0x83e74321a50f064,0x154d083e779e4351,0x32b50f154d070945,0xd07440d25154d074,0xe9154d0743d95154,0x74322c07b72d7432,0x507b74324a07b03d,0x2507b803d745dd32,0xc8d74326dd507b73,0x2507b89e748c3250,0x7b7499e32507b743,0xd07b71d7ac432f90,0x2afd07b71d74328d,0x5a7432107b1bd743,0x510c50f743210a9e,0x643251d50f07432,0x2f50f1064321e50f,0x8d7432e910c8d743,0x8e10c8d7432f910c,0x321060f0c8d74321,0x7b743510c8d08e74,0x1160f06432f967d0,0x906432260f106432,0x32c2da906432c0da,0x5099d6432a972964,0x1977435a90696432,0x432a9075a74325a9,0x90190a743250ded6,0xd643da5a906432a,0x4327aa906432a908,0xcaa900a7327aa905,0x906432a90d0d6432,0x4325a91a6432d4da,0x5a9039743d95a906,0x69643d950e4d6432,0x41b21075a741b510,0x210d0d71b327a106,0x97432360f10641b3,0xa32102b741b25103,0x99aa72a32102b642,0x42a210998742a210,0x102b74b325109dd7,0xea4b32109974b325,0x99874358d510997,0xf4b32109974b251,0x9974b251099aa746,0x9989d74b358d510,0x764b32102964b351,0x74b25107964b2510,0x2b997ea32102b99,0x7432102b29732e91,0x2c102b7325102b89,0x2b6ac325102b7432,0x9325102b7ea3210,0x102b7325102b24d7,0x632e9102b6325b9e,0x22c102b632102b29,0x9969642109929873,0x97ea421079974510,0x56a0997ea4210997,0x9974325102fd7432,0x6c251099743da510,0x903d725109988974,0x422c109987432109,0x510997432510c9e7,0x425109971d74383d,85115609147435415,0x74321011d9974321,0x1042e7432109925d,0x74e1d25109974325,0x103999743d951099,0x7f1d432c0d107425,0x80d7f1d3210190a,0x1d327a106f1d4321,0x251077432d9e106f,0x747d32510197447d,0xb904c7443d32104c,0x72a3210194c74325,0x4c64d72a32104c89,0x743210560f643210,0xd11967432105b4c,0x297431669296432c,0x3211962970942176,0x9889743da1629609,0x43210c5d29732162,0x10629743211a6297,0x97432105c29743d9,0x3293e16643213962,0x56a76743d9162964,0x7670925119767432,0x40d210767432111d,0x6797425107c5d74,0x2510c5d797440d21,0x9c5d74321195b674,0x42a3da1067325101,0xc2106743da1060a7,0xe746c21060a742a6,0x7a106897432106a3,0x64d7325105c89732,0x32163d66432163d6,0x803d745dd3210674,0x7432106e9e732106,0x6dd10674322c105c,0x9e74325100bd7432,0x3251b3e67432510f,0xd66473d321c7d674,0x9473d210674321c7,0x1067473d21065970,0xbfd3210670942f5d,0x10670932a5d10674,0x3211a6c1d7432cfd,0xdc1d7432106dfd74,0xa3210add74321013,0x6742a3210bdd742,0x3210c5d742ae1d21,0x6742a3211a6742a,0x2a32105c742a3d91,0xca10674321f3d664,0xd66cb3210687cb32,0xb32160ae6cb321f3,0xe1067cb32106aa7c,0x43210624d7cb321a,39501566055]
theorem stop_l_6_0 : ae true stop_T 6 stop_d_6_0 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 438 [0x9213515190f4190f,0x8924102905941206,0xf3290f1242418921,0x1201059290241390,0x90f019490f042120,0x68921201951390f2,0x7397190606930650,0xf130303150349049,0x10730590f1903590,0x1212912912912107,0x40150690f15a720f,0x202b690f41291229,0x7542790f402790f0,0x740404890f07101,0x14071970f10990f1,0x1424241471215014,0x1409010106929057,0x40f1091791791024,73369376078723405,0x2470fb90fa90f79,0x794079212121e92,0xc90f990e97917913,0x1e90790790790e90,0x790790e90990e979,0x9109d90f99097910,0x40404048a0090210,0xa0fc90f0a0ff90f1,0xf404041a0f2a0f1,0x20498af903030a9,0x9a14930608780302,0x10515215279a2749,0x5293101369257218,0x1cab98a752740210,0x40d60f41424029a7,0x4a0f190a0f5a13b1,0x2a0f194a0f091a0f,0xb5b4b15a070f7414,0x9a0f5b8a0f07a0f4,0xf9a0f7a0f20aa0f5,0xa493a24918a0faa0,0x121aa23a2aaca0fa,0xf01da0f48890f053,3424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := az stop_W 250 [0x624d732d9e7a106,0x7432ae21067327a1,0x21060a74321063ae,0xa743211a60a74e1d,0x2105c0a743d91060,0x106743210f7d6743,0x4321048d674efd32,0x51062e7432148d66,0x2e74325168d67432,0x258bd1a674325107,0xed743251a606d743,0x3210c6d643211a6e,0x9102b743210b2d64,0x5d732a9102b6432a,0xa91099874321099b,0x3d7432104cb3d742,0xd321067432163d6b,0x2e7321068b5d74fe,0x32a9105c74321065,0xdd9974320fd10674,0xa909dd997432a907,0x997432a90c3e6432,0x32a909964b432a90,0x996432a902b9974b,0x432a902b632a902b,0x9034d99732a902b5,0x79642a907996432a,0x2a901999742a9099,0x997432a909989743,0xffd0996432a9d3e0,0x432a9099b3d742a9,0xe099742a9099b3d6,0xa9099b5d7432a900,0xaa742aba90996432,0xa9099aa6432a9099,0xeb7432caa9099742,0x92a90996432a9099,0x98709432a9099744,0x42a909986432a909,0x9074c7432a90e3e6,0x6432a904c797432a,0x904c89632a90194c,0x7432a9ffd04c732a,0xe04c6432a904cb3d,0x2a904cb5d632a900,0x99d7432a9061fd73,0x4320699d6432a906,0xa91976743a906696,0x9742a9076b3d7432,0x6ded642a906b3d7,0x906743daa9066432,0x32a906889746c32a,0x2a9067432a9668e6,0x2d3e06b3d74660f3,0x7432a907ddb3d743,0xb3d7432a9d1d6b3d,0x9063d67432a963d6,0x67432a963d66432a,0x68b5d74fed32a90,0x67432a90add632a9,0xa90bdd6493d32a90,0xe74e1d32a9067432,0xa90c5d6432a90652,0x9066432a91a66432,0x6432a9013d643d9a,0x2a903967432a905c,0x4d6432a90fd06743,0x3d906e4d64321a6e,0xe4d6432013de4d64,0x8d321c7d6743205c,0x59709478d2106747,0x21082e67478d2106,0x674760f321067094,0x860f670932103fd,0x743211a6cdd74321,0x3dcdd7432106960f,0x41b32102b7432101,0x1099aa71b32102b6,0x9741b210998741b2,0x21013d6fad432109,0xc79741b21074c743,0x3210194c741b2104,0x6961b32104c8971b,0x41b211976741b106,0xda106741b326a067,0x9741b6c2106741b3,0x610e8971b210688,0x6741b3210f3e7321,0x10671d741b383d10,0x7432106a60f741b2,0x32106741b3210add,0x41b3210bdd74b60f,0x2106741be1d21067,0x1b3210c5d74c60f3,0x9106741b3211a674,0x741b32105c741b3d,0x2122e6741b210396,0x41b3d60f106741b3,0x21069dd7432105c6,0x9974b32102b674b3,0xf3d6997f1d4b3210,0x74358d1069974321,0x32109974b2106998,0xb321f3d6997fad4b,0x69974b210699aa74,0x69989d74b358d10,0x874b32ca10674b31,0x64b2106864b32106,0x4b21067964b21076,0x161ad64b321f3d66,0x674b32106aa74b32,0x58d10664b3258d10,0x9974b310689d64b3,0x32102b997432105c,0xb632105c2b997f1d,0x102b6897f1d32102,0x2b67ac32102b6732,0x732105c2b6093210,0x102b6732102b624d,0xf1d4210799732b9e,0x9997f1d421099797,0x21099897f1d32101,0x6432109920e7f1d3,0x1197699741069969,0x2fd74326a0699742,0x43da106997432106,0x99889746c2106997,0x9743210c9e672106,0x69971d74383d1069,0x7432104e09974210,0x21099743e60f2106,0x743210642e74314e,0x1a69974e1d210699,0x9743d91069974321,0x3211976742103969,0x673210620e897f1d,0xd2106797447d2107,0xc747d32101967447,0x119764c7432b9064,0xd7432124e04c732,0x9421767974321766,0x9063a743b9066960,0xf6432b919767432b,0x32b9068743206f60,0x76697cc431066974,0x7094107669743119,0x2119767094310669,0x1a6643211a767cc3,0xa7432a2e10774321,0x32a2e10632119763,0x6a7664326a197674,0x767412d321767432,0x921197660932119,0xd910767321197687,0x13d6421076c5d743,0x974321075c742107,0x2139679743210fb7,0xf6432d6d0679743,0x3211a67974321007,0x67974334e1067974,0x2106c5d79743d910,0x5c797421013d7964,274960]
theorem stop_l_6_1 : ae true stop_T 6 stop_d_6_1 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 729 [0xf8990f0d60f34780,0x4024da0f24241ea0,0xa0f495260530ca0f,0x96b229134ca0b0ff,0x99009990516b7218,0x93b0f99099902b0f,0xf14b0f090099900,0xf7b0f6b0f2b0f5b,0xb0f15b0fb95a496b,0x198b0f095156b0f8,0x129ab0f9b0f17b0f,0x1cb0fda7b15101f9,0xa9b0f108b10adb0f,0x1c0f0c0ffb0f17bd,0xda10da8b3c0f2c0f,0x4c0f109b1ab0f99,0x9905c0f10189890f,0x908c0f101ab06c0f,0x199ac0f1ab09c0f9,0xf99109b99019b10,0x5bb1ac0f5109b1bc,0xaa60f1ec0f0dc0f1,0xd0ff90150bb1cb0,0xf2d0f0a11d0fcb0,0x5d0f105db5c0f13d,0xbc0f6d0f1390f910,0x9d0f8d0f7d0fbb39,0x4c0f0c0f701ad0f,0xd0f6c0fcd0f1bd0f,0xd40f010b10f039d,0x390101c0f10390a,0xe0f10fd0f1ed0f,0x4900a2e0f11e0fab,0xdb8b4e0f3e0f0490,0x910a70f105a1dd0f,0xb201eb02b5e0f212,0x49207e0f2049121e,0xc0f29b915bbb9152,0xf1505e0f8e0f15ad,0x752b92ebcb290ec0,0x20d0f020e10f729,0x9e0f3d0f392d0f05,0xa05d0f39dbae0f0,0xd0fb915f91be0f51,0xf2958d0f13bbe0f7,0x6d0f3b5a293b19d0,0xd0f8e0f17e0fad0f,75115403756372124,0xd0f212ee0fde0f39,0xf2290e0f15fe0f1f,0x21e0f4969272320,0xf07b572122e0f392,0x53e0f297ce0fae0,0x689024924e0f195,0xf5b1f0f00f0f4b6,0xf0f0f89203f0f52f,0x11a011f0f3f0f2f0,0x1a7b0d40f00911a0,0xf25f0f0109a102ea,0x127f961275f0f6f0,0x8f0f01adaba60ea0,0xfea8f0f2ba0e901,0xf8b1db0f029f0fcb,0xf8f0fb90fba1a9f0,0xf9f0faf0ffb0fb90,0xfe92c0f01c0f470,0x98120aa1baaf0f3c,0x23a249212123a214,0xa89283a491aabf0f,0xbabf0f892823a23,0x901a9979081aba1a,0xabe90995c0f60e97,0x9df0f0e90cf0f11a,0xfdf0f0e97901a997,0x6ef0f8a0e90998c0,0xcb8a20ec0f091049,0xf16ff0ff9027ff0f,0xf22d0f02ef0f1d0,0xf921f9021f9db13d,0xd0f2ed0f012ea0f0,0xe0f021e0feacf0ff,0xf001fca623e0f022,0x926aeb9a001f2001,0x212b9521101f515b,0x9fb401ffafa1201f,0xf249b9fa692fafb5,0x1fb9720626a06101,0xf5701fff0f5f0f60,0x801f8925925b9401,0xf2069269259fb692,0x96a06201f6a01801,135707]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := az stop_W 250 [0x692e64381d211967,0x6432106170f74320,0x196c5d7432270f10,0x673210195c63210,0x81dda106746c3da1,0xd8973da106889743,0xc321010d743210a9,0xa9d7432106a9d746,0x43210a9d646c3210,0x5c8897432105c897,0x9632105c68973210,0x1010d889732105c8,0x70f648c32105c732,0x432105cec7432103,0xbd71d7ac432105c7,0x432100bd67432100,0x4ae71d7432100bd6,0x6432106f9e743210,0x2ab11a674321b3e6,0xaa709a2d32106743,0x21013daa743211a6,0x8d6743210662e743,0x32168d66493d3216,89355329104619124,0x43210672e7432ca1,0x211a6744921013d6,0xa674321068b74349,0x49d9106709349211,0x70934910630d7093,0x21068b609321068b,0xd911a67421068b63,0x30d643d911a66432,0x643211a6874311a6,0x1a606d64328bd1a6,0xd743211a5ae67432,0x9161ad643211a660,0x3d709432105c743d,0x3d470f7432d8d101,0x4321013d87432101,0x105c597421013d86,0x8597321068b87432,0x43210395c732105c,0x5c1c743267d105c7,0x32570f105c743210,0x10d7fad432105c74,0x3210391c74321039,0x670f64310396bb74,0x43dac0d510743210,0xd107325109bd897,0x432c0d10708d432c,0x106432770f106e8d,0x210870f64d3d2c0d,0xd297432970f10643,0x1972d2974326a0b4,0x74321030e2973210,0x298a743da4a1029,0x21072d2989743da1,0xe29643210296ae73,0x43217ae296432140,0x98ae74321050e297,0x3210299ae7432102,0xbae74321029aae74,0xd1044e7432c0d10,0x443d3da10297432c,0x2974a70f3210297,0x32109bd74b70f321,0x742c0d1054e6c3d4,0x102973210199bd29,0x9bd2989743dac0d,0x74c70f3210297321,0x929632c2d6a01929,0x32b903a29743b906,0x9297cc4310692974,0x41076929743103a6,0x9870943106929709,0x210cae3a74310692,0x3a1c743210cae643,0x643d910729743210,0x2d70f10642107c6d,0x88974210c6d79643,0x26a06b2973211929,0x297326a019298743,0x192992d7434926a0,0x43101923d2974321,0x39297432101962d7,0x43210e70f6432119,0xb2d874321019b2d7,0x321019b2d6321019,0x3929873210191c87,0x46c3da1029732119,0x88974381dda10297,0x49da102973da1029,0x89743da10298743,0x432c2e106432c2e1,0xd889743210b2d897,0x3210b2d8963210b2,0xf70f632101c8897,0x434983d102974321,0x21029743210080f6,0x3210c6daa743180f,0xdeb7432ca10b2d74,0x49d91029743210b2,0x98b643210298b743,0x449210298b732102,0x210c6d64210298b6,0xd8643210c6d87093,0x4210298b873210c6,0x9b2d74210b2d8597,0x4310bb2987432103,0xf8d07431039bb297,0x324a15b0c743d951,0xb0c7432100c60e74,0xc915b0c7432570e5,0xc7432100c57d7432,0x100c8b74325180e0,0xc70932fa100c7325,0x280f1064321390c1,0xf6432380f106432,0x3210580f64321048,0x25106420d2515b64,0x620d27a5106cb20d,0xd2fa106420d23c10,0x106420d251396420,0x20d2f9106420d2e9,0x106680f20d251064,0x880f10620d2780f5,0x20d2980f106420d2,0xe106420d25dae064,0xd2fae106420d2ea,0x87432598d0ddd742,0x2e13b0742598d3b0,0xb06cb2513b06432d,0x40d2513b0727a513,0xa13b06423c13b064,0xb06432e913b0742f,0x742f913b0642e913,0x5a742598d3b0ddd,0xa80f3b0642598d3b,0x6425b80f3b06425,0xf513b06c80f2513b,0x64250be3b062d80,0xf13b06425e80f3b,0x642090f13b0642f8,0xb0190f642d2e13b0,0x4251290f3b074213,0x2f910633d32e9106,0x632390f510633d3,0x90f10633d32490f1,0x43251db5b733d325,0x51db073251dba1d6,0x6323c1db0640d32,0x3251db39632fa1db,0xf91db0632e91db06,0x325d7d690fdb0732,0x7325d7ddb0790f7,0xdb00a72a325d7ddb,0x25890fdb06325d7d,0xdb07325990fdb063,0x50bedb06a90f3251,0xdb06325daedb0632,0x32fae1db0632eae1,0xc90f632b90f1db06,0x63251db5b6321db0,0x10e90f63251d90f0,0x1063251f90f06325,52470005]
theorem stop_l_6_2 : ae true stop_T 6 stop_d_6_2 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 374 [0xf232b601f06f0f72,0x6a01f5901f060801,0x1f17169e0f1901f,0x92a01f606ae0f06b,0xfc01f616f9160620,0xe01f89b97f913d01,0xfde0f1013e01f20,0x1fb60f69ee0f7b6,0xf0fe0f169b60f69f,0xf0c311f211f0c011,0x411f311f211f1411,0x98924920611f511f,0x811f2749711f0c24,0x96ba11f911f2b969,0x11f49231692491c6,0x20011f11f0f6067,0x30c11f1c11f011f,0xf060997901060606,0x1931606d11f1a8b0,0x212b1051a905a930,0x20f13220f5491319,0x1c9159c91715151a,0xf021f590b1596926,0x192909021f209121,0x1f0b2c0b19291229,0xf421f321f822c612,0xb521f3321f19521,0xf1313181421f190b,0xf8721f1381328621,0x821f2c1821f31721,0x9410718450a9a9,0xf171302104130301,0x1210092160675921,0xa21f010921f60640,0x100921210b10f391,0x8010a21f60121212,0x1a50f13418010801,73752607745646880,0x1fa80f0d21fc21f5,0xe21f1201060202e2,0x80920901a50f13c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := az stop_W 250 [0x2a0f6432511a0f07,0x74323a0f10643210,0x4a0f643213942d1c,0x74325a0f10643210,0x69797435106977d,0x925119779709451,0x697970942579a797,0x425179c797094517,0x9090e6432506a0f6,0x74325b90edd7435b,0x2bd07ea432b9035d,0x2b9045d5a74325b9,0x1be7435b9069643,0xc430b5b9074325b9,0x9077430b5b903a7c,0x430b5b9070940b5b,0x907430b5b905a7ea,0xb5b908709430b5b,0x697cc435b9069743,0x5b907697435b903a,0x974325b9a3d07094,0x3b0696435b90e0d6,0xabd435b9069745b9,0x9697435b9a3d0697,0x5b9069897435b901,0x69745b902d069643,0xb90695a7ea435b90,0x8709435b90697435,0x2507a0f6435b9069,0x3a7435b9023d643,0x43258a0f064325b9,0xe5b9064322adb906,0x77481d25b9064364,0x5b9039743221db90,0x743221db903a7432,0x44d6432b9044d3a,0x425b907c3a7432b9,0x3a897325b90193a7,0x5b902d03a7325b90,0x90774325b93ad642,0x46c25b907743da5b,0xb90774325b9fdd07,0x325b900ed7473d25,0xbd074325b911d774,0xd25b90774325b9b,0x774374e25b90744,0x5b9084e7493d25b9,0xc74e1d25b9077432,0xd95b90774325b909,0x9c6425b9079c743,0x6432e9b9077425b9,0xb901987432509a0f,0xb90643da5b906325,0x4325b9018d746c25,0x5b9064325b90f4d7,0x6446d25b9064e1d2,0x32fab90643d95b90,0x510697432f9b9064,0x7435090e9a62be43,0x35d9a743250edd9a,0x4394e509a6ea4320,0xd509a709d32509a6,0x73295d509a643295,0xd9a5a743252bd09a,0xc4350699a7432045,0x99a743503a699a7c,0xbe50699a70945076,0x7abd4350699a7433,0x699a7435a3d0699a,0x350699a5a7ea4350,0x9a87094350699a74,0x435023d9a6435069,0xad09a6432cbd09a6,0xa74364e509a64322,0xd03a9a743221d079,0x743221d09a643221,0x4d9a6432044d3a9a,0x432500ed9a743204,0xd09a7432511d79a7,0x40d25079a74325bb,0x79a743d95079a74,0x432509a72d7432e9,0x509a7ea4324a09a7,0x3209a5a8a7487d32,0xa509a7cb32509a64,0x5d7327a509a64327,0xd32509a7432509a2,0x9a643d9509a6440,0x87432fa09a64323c,0x32e909a6432e909a,0x909a6432f909a874,0x96430b5a4e06432f,0x510790e7435a4e06,0x7432e6d10edd7094,0xaa0f6430b510edd,0x5d743510f2e64321,0x51035d7ea430b103,0x743ba0f51060940b,0x1d735d74321074fd,0x742510798e743211,0x109c7094e6d51069,0x94251780d742e6d5,0xe0696430b5a0e060,0x4325a0e03a7435a0,0x1069709494e51077,0x9d325103a709d435,0x1069709d30b51060,0x9d351069609d325,0x45d609295d51077,0x30b95d51063295d1,0xf2e697395d510696,0x945106997d743510,0x97d742ca0f510770,0x3251b4e77425109c,0xd077430b512bd074,0xb1045d5a7092512b,0x70940b51045d7430,0x5107697cc4351069,0xbe6430b5f6d06094,0x940b5106b7435104,0xb0e06090b5106b60,0x6430bcbd106430b5,0xa0f5106430b2ad10,0xa7430b21d107743d,0x21d106430b21d103,0x430b1044d3a7430b,0x5103a7430b1044d6,0x40b5103a5970940b,0x11d77430b5100ed7,0x30b51bbd07430b51,0x1077440d0b510774,0x940b5109c743cad5,0x1077094cad510770,0xc3251a3d07430be9,0x69709251a3d077c,0x17ea0f697432cbd1,0x97451a3d3b077435,0x5107697cc4513b06,0xccabd3510697c4e4,0x69709abd5107697,0x176903e7cc351a3d,0x7435fa0f07697435,0xd06960951a3d0769,0xcc351019697435f6,0x1a697cc351069897,0x435104be69743510,0xd10696435b0e0696,0x97432ad1069643cb,0x10396974321d1076,0x6964321d10696435,0x103a69897431044d,0x769743513ad69635,0x12d51076974356a0,0xe7d7095101976974,0x46c5107697435107,0x9c0e709510769897,0x51076964d7435106,0xbd69743515be0774,0x51076971d743510d,0x76974351d4e06974,0x5111d7697456d510,0x6974351bbd069743,0x5109c697440d5107,0x770945107c9d743,0x1079c697094516be,0x6970945109c69745,18539285263]
theorem stop_l_6_3 : ae true stop_T 6 stop_d_6_3 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 368 [0x7b21f3f21f12ca54,0x391394a094515910,0x1131f5031f031f4a,0x5431f1331f231f59,0x9731f5631f531f1,0x3909831f5831f395,0x3951a31f39931f09,0x91709139091b31f5,0x71c31f631f131f60,0x31f3917d31f14395,0xf5939e31f517091d,0x1f4231f7395a4a31,0x1453917395939133,0x731f594539431f69,0x59141f041ff31f09,0xc31fb31f531f6121,0x41f7109141242509,0xf241f14a0914a092,0x541f59d9441f5341,0xa61641f341f67091,0x59694b70f4a46194,0xf741f1641f541f64,0x89614a0914a09741,0x91b10f101194a61,0x41f941fc9841f1c9,0x1f031f3009a41f18,0x170f498a30941f24,0x130910a13ca41f15,0x9809570f013a130a,0xa841f01010090180,0xfb41fb41f3242510,0xf1d9b41f1941fb80,0xae41fd41f092ac41,0xc361f41f06131f12,0x1f3c41f4c14c1914,0xfb70f331f3e60f23,0x41f1b1151f069431,0x2af41f06531f51be,0x351fd9831f55c14,0x51f351f59351fd95,0x551f10451f2a5d94,0xf31015c139fad939,0x90c90651f341f631,0x1f851f395751f10c,0x1f551f931ffbd940,0x91951fa31f951f75,0x3916c1c959d93953,0x731f591c95036cc9,42271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := az stop_W 250 [0x76974351e9d0697,0x974356a069643e91,0x1019697412d35106,0x643510e7d8970935,0xc351069743510e7d,0x8970935106989746,0x5106964d73510698,0x696435106903d743,0x566d10696474d510,0xbe0619d435106974,0x435106971d743515,0x10697456d3510697,0xcb435106970942a5,0xa510696cb3510696,0x696094510690a737,0x5106951d6484d510,0x69743510d0d6974,0x43516be07440d351,0x10696433c1069609,0x69643e91069643fa,0x9251792d643f910,0x723d7cc4351023d7,0x4325103bd7094510,0x3bd6cc325103bd7,0xd742510700d73251,0x10700d6092510700,0x6b70925106b9c725,0x76b30d709d95107,0x6437be5f6d060951,0x3de4e6435f6d023d,0x4325101b0f743502,0x1000d743251000d7,0xb73251000d609325,0x6b30d7093d95106,0xf64251000d609351,0x25131d76325102b0,0x3a74325b0e03a709,0x2ad103a6432cbd10,0xd3a70922ad107632,0xd103a55d7325103b,0x7094221d10773221,0x7fb3a74221d107c7,0x221d1073a5974321,0x3217fb6432107fb7,0x44d74221d1075974,0x2513a3ad70942107,0x3972510700d3a743,0x103944d743221d10,0x7c74351039bb7432,0x21d107c643221d10,0x973221d103a89742,0x7c44d63221d103a5,0x7432103a62d74210,0x3a897321044d3a89,0x325103b0f73da510,0x3d7322cc9103a74,0xb325103a7325103a,0xd3a74323c103a7c,0x732fa103a6325100,0x88d7432513ad4b0f,0x3250788d74325019,0x5103974325088d64,0x7746cda5107743da,0x2e51077481dda510,0x107743e2e510643e,0xc2107f9d746c2ebd,0x4d7432c910c0e746,0x5105b0f742c91076,0xa743218be05a7432,0x51f4e77474d21075,0x7432d8e10dbd7432,0xc8e7432106b0fdbd,0x9be5107743510dbd,0x771d7439be510643,0xfd10771d7428dd10,0x5e7405e25107742a,0x4251fdd074251071,0x5e74251fdd059709,0xfd25107709425102,0x77092a5d510774b,0x25107dfd742cfd51,0x1bd74324a111d774,0x42a25109c7432107,0x7b0f70987d251077,0x927a51077cb32510,0x751d7425109c0a70,0x32c9111d77ea4210,0x7d9d7432107abe74,0x925c9109c742510,0x910770925107d9d7,0x5c910730d709d95c,0xe74325bbe11d7709,0xdbe5a7432511d7cb,0x74efd25107743210,0x2510774251078b0f,0xc74251078b709a2d,0xd951077094925109,0x949510730d70949,0x5109c709251078b7,0x7432a8d109c743d9,0x9cc9d743210b9d9c,0x77092fa107643510,0x42f910770942e910,0x9d70942a8d107709,0x951079c70942107b,0x9c742a8d1079c74d,0x79cc9d742107b9d,0x70942a8d109c7451,0xcc9d7094210b9d9c,0x5109ce8e70945109,0xd7425109c07d7094,0x7d30d74528d10730,0x42e9107597451070,0xfa107c6423c107c6,0xd07432e91e9d0742,0x3217fb87432f91e9,0xad1064324ad11a64,0x64329b0f10643d94,0x10ab0f643d910fbd,0x490d3213910d7432,0xf8e7490d35139bb7,0x32bb0f1064325139,0xf10643210cb0f64,0x3213910d797432db,0x5106435139bb7974,0x325d6d0397eb0f32,0x39743217d103974,0x325d6d39643276d1,0xcd0643276dd6d064,0x276d0cd0643217d0,0x79642510fb0f643,0x51a06d797092ebe1,0x9742510dfd797432,0xfa1079642510d9d7,0x7964a0dd95106092,0x3c10d0e64511a30d,0xf10643d91cd10642,0x43d9102cd64320c0,0x2e9106432101c0f6,0x794d32f910694d3,0xd92d640d3251b0d,0x63d951b0d063251b,0xa1b0d06323c1b0d0,0xd0632e91b0d0632f,0x5f6db0d0632f91b0,0xd06351b0d023d632,0xb0d01ed6325ad1b0,0x74324a111dbc7321,0x2c0f0643210bc1bd,0xf6323c0f51063251,0x25c0f106432104c0,0x9c7432e9109c743,0x4321fbbc87432f91,0xda56a064321fbbc6,0x1d74325119b6d743,0x2506c0f643256a0a,0x4d743256a035e743,0x6a0b4d742a326a0b,0x43256afbe0709325,0xce74326a06ad0a7,0x256a1ce0743256a0,0x3e643256a053e743,0x4356a023d6432505,0x6b74356a06b45e7,0x3256a0397093256a,288390527332]
theorem stop_l_6_4 : ae true stop_T 6 stop_d_6_4 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 422 [0x39651f541fb31f31,0x51fc917cb51fd905,0xc1c939d910107c5b,0x1010a01009013a13,0xc901015c0c90090,0x1f8925d51f13d941,0xf51fe51fd41f10c4,0x2a09261f161f061f,0xf51f42ae41fe51f4,0x1f461f361f150309,0x1f361f761f661f56,0x72142961f0861f46,0xa61f1a61f210131,0x1f7ac61f0d31f67a,0x67d61fe61fd61fc6,0xf171f071ff61f760,0xff41f641fc31f271,0x3194c8c08c7a6651,0xfa905019303e61f1,0xf13131310471fd50,0x1f851f5921310471,0x1f671f571f720f70,0x31f5843408025977,0x404140918469069e,0x70f1901293871f16,0x9e60f6c0871f5951,0x41f29ca971f46906,0x670f013c80f31037,0x8892a71f48a71f02,0x229b97b71fb71f20,0x71f700f088943174,0xf8d71f180c71f31c,0x21590d71f190e71,0x51f67aa51f19367a,0x9f71ff31f61b2191,0x81f141f591b041f1,0xf1b081f281f181f0,0xf0381f18c022a281,0x1f481f103627a381,0x3030410137581f58,0x302904030303031,0x1862023232121243,0x90436a343179024,0x1f130e71f8031818,0x39245681f66a63e7,0x81f781fb40f0b40f,0x705940781f4410f8,0xf390590981f59050,0x570d9a81f595021,4447471308841]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := az stop_W 250 [0x6d6a0643257c0f06,0x874326a01ed64327,0x56ae0e63256a070d,0x43565e01955e7432,0xb6d7356a01945e87,0xf6a019743256a19,0x43256a195b74328c,0x7d73256a9c0f0197,0x56a050d743256a0a,0x643256a051d7432,0xd3256a0627d3256a,0xa0643256a065d7a2,0x6432fa6a0643d956,0xe32509b7432f96a0,0x742a320b4d9b742c,0x509b7093250b4d9b,0x4ce32509b743ce32,0x9b643206ad9b0a74,0x3217d09b6435023d,0xd09b643276d09b64,0x743201ed9b64325a,0xc909b74325195b9b,0xb6cb32509b642a32,0x209b0aba7327a509,0x9b7484d32509b743,0xd32509b709325c90,0xb6440d32509b74d3,0x4323c09b643d9509,0x2e909b6432fa09b6,0x35e7432f909b643,0x3210ac0f6432f0e1,0x43e7432510bc0f74,0x1195bb4d74321019,0x73251019cc0f7432,0x103cd7432511980e,0x92511992d64325ad,0x3d7412d351023d70,0x51063e7093510192,0xd74251063e6432,0x5101900d63251019,0x9397432119391c72,0x251193974391d511,0xd70925119396093,0x7d1019743217d107,0x93276d1019709321,0x1987432119c4d60,0x25ad105ce7325ad1,0xd7432510dc0f743,0x91070d7473d25107,0x873251000d87432e,0xc0fe0e732e91070d,0x324a1075e743251e,0x972d73251075e874,0xa101903d7322c101,0x975dd32510197324,0x6ce00a7326dd5101,0x7432511940e74321,0x1019708d3210190a,0x25101915e705e325,0x197093251085e73,0x5d5101970973d251,0x7bfd32510197092f,0x1972d732cfd51019,0x324a1195b72a3210,0x7ce7432101960e74,0x570e195b73251019,0x74325195b95e7432,0xb4cd78ce3251195b,0x2c91195b73251195,0xb87093251195b743,0x2101957d73251195,0xe743219ce00a743,0x51ace08709325103,0x5e7093251001e732,0x510198b70932510a,0x1970932e91019732,0x101930d70932f910,0x101907d30d73528d,0x1c87323c10198735,0xd511939873211939,0x8732101962d87391,0xebd106338d55cd10,0x4338d10f9d64338d,0x10f9d643daebd106,0x63da86d510643da,0xa51004d743fc0f51,0xd743da5105b743d,0xa51080d743da5105,0x91063da7a510643d,0x9743daf910643dae,0x10fb8974321062d8,0x39746c3510bb7432,0x1039f9d7432ebd10,0xd746c25105b7432,0xc3210fb746c25108,0xce8743510d0f0646,0x2510cce89732510b,0xd89732510dce8973,0x2510a3e87325104c,0x108973510bb88973,0x3210fb889732e9f9,0xcd106321062d8897,0x64321d0f10643d96,0x102d0f643d9107cd,0x1064a0d2515b6432,0xd27a5106cba0d25,0xfa1064a0d23c106a,0x64a0d2513964a0d2,0xd2f91064a0d2e910,0x6a0d2ece51064a0,0x217d1064a0d25d6d,0x74a0d276d1064a0d,0x25107c643d95107c,0x2d6440d25107c7cb,0x4d95107c642517c9,0x9107c6432e9107c7,0x7c642f9107c642e,0x425f6d07c6295d51,0xf07c745107c23d6,0x325104d0f742513d,0xd1c74321c4d61d64,0x2105d0f643213961,0xd0f74326d0f10643,0x108d0f64351034d7,0xd7432134d04d6325,0x4da1d64321034d72,0x32c91034d8743213,0xd03d74325109d0f7,0x22c1050e74321004,0xb5e7432ad0f10643,0x10a1d64d74324a10,0x6322c10a1d87432,0xc91063d7432bd0f1,0xf7432510cd0f7432,0x86d5106432510dd0,0x873286d5103973d9,0x510ed0f732510b5e,0xf7325103903d7432,0x100e0f7432510fd0,0x7432180d29d64325,0x1029d64327a1029d,0x74321d0d29d6327a,0x40e5a74325101e0f,0x774d327a10643210,0xf106474d3210d0d,0x474d25103974322e,0x4e0f74325103e0f7,0x2566d10397432510,0x80d743210f4e0a74,0xd327a10608d43210,0x5e0f7432fce10608,0x210f0d24d7432510,0x24d732fce7a10643,0x16e0f07327a10f0d,0xd747ad2f91064325,0x1005d7440d251005,0x742f91005d6432e9,0xaba72a32c91016d,0x2fa1016d6321016d,0xa7432141d057d73,0xc9101de743210de0,0xd64325107e0f7325,0xf9109cd732fa108c,0x1d7cb3251d1d6432,0x7a51d1d64327a51d,0x1d64d3d251d1d632,0xd951d1d6496d251d,0xd1d64323c1d1d643,4403105]
theorem stop_l_6_5 : ae true stop_T 6 stop_d_6_5 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 310 [0x62a81f0202290290,0x4024d920505881f7,0x9609c81f0c81f290,0x9009d81fb40f4021,0xf8201906020d81f0,0x24881f29ac81f781,0xa81f52e81f03d989,0xc2932091f0f81f09,0x2ac9c059acb81f59,0x3bcbc25c24919603,0x404190491f1491f0,0x9591f29591f15403,0xf483c78691f74710,0x94e80f1d80f0d81,0x6319ac9c2cbc2196,0x8540692808791f03,0x791f080700f08080,0x30303891f06791f3,0x617c42606129891f,0x6030100941072121,0x91602106210410,0x1291c9173991f121,0x51a91f47a91f2149,0x205051a91f091930,0x348481543930539,0x804030141409431,0xf848080818086084,0xb91f014303180c70,0x41090b91f409b91f,303174409]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := az stop_W 250 [0x91d1d6432e91d1d6,0xd7cb3251e2d6432f,0xa51e2d64327a51e2,0x2d643d951e2d6327,0x32fa1e2d64323c1e,0x1e2d6432e91e2d64,0x643d9acd106432f9,0x9bcd1064328e0f10,0x1e74329e0f10643d,0xfa153d0643251391,0xd06435153d039743,0x2fa37d10643f9153,0xd743510d5dae0f73,0xce0f7432be0f10d5,0x3251d5d397432510,0x50d7432f910d5d74,0x3d5103974383d510,0x6d74383df9106438,0xd10b6d74328dd10b,0x35107fd71d7432af,0x9e743210b6d4ae74,0xb6d7fd743210b6d0,0x321033e71d743510,0x397432f91039d74,0x2510de0f7449d251,0xf74251039a7d743,0x510fe0f7432510ee,0x106325100f0f6432,0x25102f0f641f0f25,0xb7d74325103f0f74,0x25104f0f7432511a,0x7d74325105f0f743,0x10c7d5970942510c,0xd7473d25101a7425,0x6f0f7473d251031,0x4325107f0f743251,0x1039742f5d5101a7,0x325108f0f7ccd325,0x9f0f7325102de874,0x2a5d5101a7432510,0xf0732a5d5103973,0x3210bf0f643251af,0xcf0f643215b04d64,0x321011d04d743210,0x50e7432111d04d64,0x32df0f10642a3210,0xdcd6432105b72d74,0x3210ef0f6321072d,0xe6432ff0f1060e74,0x24a10f7d7432103d,0xe7432570e04cd743,0x5105b7432504cd95,0x447d25105b7478d2,0x5ba1d643210001f6,0x7432510101f74321,0x5105b743251e3d5b,0x432510201f74e1d2,0x5105b7432511a5b7,0xd743210301f643d9,0x57d64321401f057,0xd7321057d8609321,0x50d74325501f050,0x150d80d643601f51,0xd64327a1050d7432,0x50d3de7327a1050,0x4321050dd0d74321,0x50d7432150dd0d6,0x2510701f7493d251,0xa743d951050d743,0x321080d743210b4e,0x6e8d327a106e8d4,0x21024d8a7432c5e1,0xd8a732c5e7a10643,0xf51080d7327a1024,0x432114d80d643801,0x1f743251e0d80d7,0xd251080d74325109,0xd7432511a80d74e1,0x13980d743d951080,0x9732510f3d874325,0x250a01f6cb325103,0xd7cb2510b01f6cb3,0x1024d87cb32510e0,0xd64327a1014d7325,0xd327a106327a1014,0x1a7327a510e3d7d3,0x3d97a5106327a510,0xc01f6327a510397,0x3d01f7a5106327a5,0xe0d7327a510e01f7,0x3251028e7327a510,0x1f6ea43273e1074,0x32111da1d643210f,0x25d7ea3210a1d874,0x910a1d8743210a1d,0x7484d2510e0d732e,0x104de7484d251039,0x321011d51d7ea432,0x51d7421051d25d64,0x103951d742510e0d,0x7d743210011f6425,0x5c910397432c910f,0x709325c9006d7092,0xd30d635c9101a30d,0x32510111f73510d9,0xd35d74325105de74,0x1f510f7d743210f7,0x3510f7d311f74321,0x11f7432114dd0d64,0x25114d3974325104,0x3987325105de8743,0xe91014d87325114d,0xd74321080e5a732,0x2d4d1064d3d3210d,0x732e91039ba74d3d,0xd0d74511f2510d0d,0x3fdd0d742510611f,0x325102bd0d732510,0xd0d7432510711f7,0xd325032e7a2d3251,0x7432538e048d7440,0x11f074325048d32e,0xd251039740d32518,0xd6425d4d10397440,0x11f0e0d732fa10f4,0x25a11f0e0d743259,0xd74325131de0d743,0xa10e0d74323c10e0,0x7432e910e0d7432f,0x510397432f910e0d,0x727d32e910627d32,0x510397a2d325101a,0x7a2d32e9106a2d32,0x59daa743210c4daa,0x32578e068d743210,0x9106493d25103974,0x25103965d7493d2f,0xc4d742f91065d64,0x32ca1062d7432ca1,0xe3d743251e3d3974,0x2f910e3d7432e910,0x1f64321062deb743,0x3250c11f643251b1,0x11f64356de0d5e64,0x97325108b643210d,0xe910397094925103,0xbd7432f910397432,0x5101a30d74325104,0x8b6325101a8b7349,0x351030d8b63d9510,0xbd8b709325104bd7,0x327de108b6325104,0x4bd8b7328de108b6,0x6427de108b642510,0x958bd06428de108b,0xd74358bd030d643d,0x6d07d7432528d006,0x43d95006d6432500,0x9101a7432511a397,0xd7432f9101a7432e,0x6deed7432509de06,0x3217d101a7432500,0xe10643276d101a74,0x43d910bde643d9ad,0x9e910643d9510397,0x59d643d9f910643d,0x943210fb7093210,0x103970942e910397,0x42103910d70942f9,0x397094210391c709,2492585232]
theorem stop_l_6_6 : ae true stop_T 6 stop_d_6_6 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 383 [0x9364894309409136,0x170510630193691,0x91f3164029080501,0xc91f34031d91f4c,0xf67d91f170f01913,0x66ce91f059529e91,0x303029971fd91f61,0x1539894030f49540,0xf7050197a0f75b4b,0x130aa0f7541519a0,0x91f4313102949313,0x691f296173490135,0x4186947229417181,0x490484802024141,0x3840808480340402,0x12760f3aa1323180,0xda0f030978418178,0x808009009030829,0x1f820f91fea0f154,0x48a71f40808020f9,0x4982920a1f800a1f,0x503030b71f294983,0x60f13031410121c9,0x4fa0f530791a50f2,0x1f2903010130b0f,0x930f01f69543030e,0x303143140913143,0x1f4211f090c40313,0x71f411f31a1f4331,0x3a1f12a1f31a1f1c,0x25a1f084a1f08013,0x1c64492296a1f269,0x41c646b239749194,0xa212130303024919,0xcdc0cc30306061c7,180530377]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := az stop_W 146 [0x396b709451039bb7,0x321ecdc4d6092510,0xc4d64321ecd59d64,0x2131d59d6432131d,0x9743210cdee5e743,0x91031d74325131d3,0x87325104bd87432e,0x1031d87325131d39,0x432d8d10c4d732e9,0x1f0c4d6323c108b6,0x320c4df11f6432e1,0x8743210c4d021f74,0x23c1039743210c4d,0x59d8732fa108b643,0x97321059d8643210,0xfa103987432fa103,0xfb59732c5e108632,0x632510398b743210,0x2f9108b632e9108b,0xb85973510bb85973,0x642510398b73210f,0x2f9108b642e9108b,0x959742e910395974,0x3910d59742f9103,0x974210391c597421,0x9bb597491d510395,0x421062d859745103,0xd6d064325d6de5d6,0x6432e90cd06432f9,0x251dde6432f90cd0,0xf106432121f10643,0x4321e5dfb6432221,0x1f0732e97a1e5d07,0x21e5d62d64325132,0x5e743251dde39743,0x106e03974325139f,0x97432ede10397435,0xe910397432fde103,0x43e91039bb74391d,0x1039fb743e910bb6,0x397432139fb6432,0x1df91039732e97a1,0xb643f91039bb7439,0x2103962d743f910b,0x39743213962d643,0x21ee103974320ee1,0x874391d1010d8743,0x106b1c874310bb1c,0x397391d5106b8732,0x39521f7432421f10,0x35621f1039743210,0x8fd74325ead03974,0xed25103974351039,0xc743216e1010d74b,0x51010d74321010d1,0x213910d62d74391d,0x7432ead03910d743,0x10d743203910d19e,0xd8fd743721f1039,0x2103910d74310391,0x42103910d9974bed,0xd64391d103910d7,0x3910dbb74391d101,0xb7431010dbb64310,0xe5103974316e510b,0x73295d510397432e,0xbb1c74321026e1c,0x7432139fb1c74351,0x391c74339e10391c,0x3210391c7432ee10,0x73295d10391c7c3d,0x391c7432103ee1c,0x4391d101c64391d1,0xbb1c7431039bb1c7,0xc74310bb1c643210,0xd51026e7432106b1,0x74324ee103974391,0x51039743210395ee,0x3251a3d03974ced2,0xebb7434ee1039bb7,0x51039bb74310395e,0x74513b039bb74ced,0x39bb733d351039bb,0x510bb77d7351a3d0,0x3974334e51039743,0x103923d74325f6d0,0xe6432567d21e6435,0x2f9121e6432e9121,0x36e6432e9136e643,0x4325821f06432f91,0x10f5e7432921f106,0x743f9106e06432f9,0x107ee7432f9106ee,0x7432a21f106432e9,0x24d87432e91046e,0x643213e0fb632e91,0x3210fb74320fbb8e,0xe743210fb997423e,0x91046e7432f9108e,17199]
theorem stop_l_6_7 : ae true stop_T 6 stop_d_6_7 := ap (nl := 327) (nx := stop_x_5) (aA stop_P_6 368 [0x21214912a40dc59,0x9a1f491209140213,0x1814860f3bcaa1f1,0x3ba1f120812ba1f,0x1f318cca1fba1f04,0x1f0da1f13ea1f1da,0xfec8fa1f080408ea,0x1f3b1f02b1fec1b1,0x2902ecfa1f3b1f2b,0x13066a0371303030,0x1930303170503013,0xf063a9a9034b1f03,0x903031903066a4b1,0x6b1f1936b1f5b1fa,0xcc6303031ec5b1f3,0x2a7b1fdc821f7b1f,0x170539303019317c,0x1f039b1f0508b1f7,0x8b1f39b1f67019ab,0x1f3cb1f2913bb1f5,0x1ffb1f2970eb1fdb,0x90193019cb1f600c,0x1c1f3db1f9b1f01,0x3c1ffb1feb1f2c1f,0xc1f190c1f304c1f3,0xfcc3c1f1c1f6c1f5,0x1f05b1fa97c1f2b1,0xab1f0303a96b1f8c,0x3293ac1f9c1fbb1f,0x1fa930a939c1f190,0x19a9cc1f30bc1fac,0xc1f363a97c1f4b1f,0x1fdc1f619304c1f8,0xfbc1f06c1ffc1fec,0xf2d1f1d1f0d1fcc1,0x94d1f673b1fdc3d1,0x9a903dc1f0193031,0xd1f50d1f5d1fa901,0x6d1f2d1f051d1f06,0x1f050d9703053d1f,0x903030303010624d,0x707030303031402,0x71f7681ff61f0f9,0x1ff907d1fea171f6,808530215]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7)
theorem stop_l_6 : ae true stop_T 6 stop_d_6 := (ad (ad (ad (ad (ad (ad (ad stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7)
def stop_x_6 := ag stop_d_6
theorem stop_n_6 : 1896 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[1,2,4,3,5,0,8,9,6,10,17,7,16,13,11,12],[18,21,19,24,29,33,25,31,23,20,28,22,14,32,38,40],[27,35,34,39,47,42,55,30,41,36,51,50,48,49,37,54],[62,75,68,61,64,67,46,58,65,715,716,98,90,413,414,516],[15,544,621,52,1072,93,78,608,60,53,515,729,103,104,80,63],[77,331,332,334,344,349,82,609,620,766,94,74,901,903,913,939],[1071,1712,1749,1857,1858,330,333,336,337,339,341,404,513,514,567,663],[790,1200,89,1457,1458,1502,1542,1766,1856,150,84,76,240,248,252,261],[262,266,267,269,293,295,308,309,317,319,324,327,328,329,343,388],[394,428,527,546,628,629,630,635,636,639,645,655,696,718,723,725],[726,727,761,770,772,773,778,819,57,95,902,904,905,945,1048,1086],[1112,1118,1177,1196,1197,1219,1239,1263,1273,85,1298,1299,1300,1315,1316,1346],[1347,1357,1361,1362,1448,1482,1500,1503,1505,1506,1550,1554,1564,59,1587,1591],[1610,1618,1773,1794,1812,1876,1890,1891,1976]]
def stop_d_7_0 : List (List Nat) := az stop_W 169 [0x5107431e325c9108,0x31e251087431e492,0x21f74b21f3251074,0x2510d21f7432510c,0x5a8432510e21f743,0x510b8d7432510b8d,0x7432510b8d884492,0x1f2510742510b8d8,0x7432510031f743f2,0x231f74131f32510,0x2a3251056e843251,0x10743251056e0a84,0x10dc72d8432331f5,0xea4324a10dc84325,0x10dc8432510431f7,0xd32510dc842a32c9,0xc8432510531f742e,0xc5a8a8487d32510d,0x32510631f743210d,0x10dc8cb32510dc74,0x327a510dc74327a5,0x510743210dc0aba8,0xd32510dc8432731f,0x809325c910dc8484,0x831f7325c910dc8,0x32510dc25d843251,0x10dc843251002e74,0x510dc8ba84d3d325,0xdc8432510931f732,0xf325107440d32510,0x7432510b31f74a31,0x10c31f743d9510dc,0xc74323c10dc74325,0x5109fd88432fa10d,0xc884325109fd7432,0x2e910dc7432e910d,0xdc7432f910dc8843,0x3251749e7432f910,0x73a843582d176974,0x251701d7432582d1,0x2d1774251701d643,0x2582d17597094258,0xd107434920ad1074,0x20ad10597094320a,0x5bd74320ad108743,0x432105bd74349210,0xd87432105bd59709,0x54a26d107432105b,0x10743526d108a743,0x26d10ba7435c926d,0x74349526d107435,0x6d105970943526d1,0x743526d10874352,0x25109ee7432566e1,0x8a74254a02d10743,0x2502d10742502d10,0x970942502d107449,0x2d108742502d105,0x42502dd31f107425,0x10742502d10e31f7,0x502d10742502d66e,0x2d10041f7f31f42,0x742502d109ee7425,0xd10ba7425c902d10,0x743251076e742502,0xa1001d74aee32510,0x7425108a01d74254,0x1001d7449251001d,0x4251001d59709425,0xd141f742510801d7,0x41f1001d74251001,0x4251001d76e74252,0x1f7341f4251001d7,0x1001d74251001d44,0x25c91001d74aee25,0x51074251001dba74,0x432510cee74bee32,0x10ba7325c932d107,0x492532d10732532d,0x5970932532d1073,0x2532d108732532d1,0xf732532d541f1073,0x6e10732532d10641,0x32532d10732532d6,0x732532d1076e7bee,0x2d10732532d10cee,0x2532d108a73254a3,0x251074dee3251073,0x325c91036d743eee,0x836d7349251036d7,0x5741f1036d732510,0xd7dee3251036d732,0x1036d73eee251036,0x325108a36d73254a,0x150d7432510841f7,0x25941f107432582d,0x107432510a41f743,0x510c41f74325b41f,0x7432582d11a7432,0x582d1074325d41f1,0x7432559e10743d9,0x82d1397432fa82d1,0x74325e41f1074325,0x5db1d8432f982d10,0x51769b1d74325174,0xd84325173ab1d843,0x17b1d74325c917b1,0x42517b1d59709425,0xb1d74325150db1d7,0xd9510b1d7432511a,0x1d7432fa10b1d743,0xf910b1d74325139b,0x7434926bd107432,0xbd10597094326bd1,0x74326bd10874326,0x217bd074349217bd,0x743217bd05970943,18020285704]
theorem stop_l_7_0 : ae true stop_T 7 stop_d_7_0 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1150 [0x3213432523840720,0x1190321301346916,0x90190f3930350140,0x902030390f290f37,0x9479092969464092,0xa041379020791507,0x490f12144a535347,0xd320590f3030a96,0xa6490f3253832d90,0xd617171638348631,0xd6814171e9086003,0xa03d0790f590f803,0x2160404632032070,0x20ea00d365316179,0x364a0203790f00d3,0x4329420325320996,0x323914141309391,0x7100d3834863f914,0x1403990f890f8381,0xf24ab9890f23209,0x9121190f2b96b929,0x390f264a990f26b,0x50aa84a121024a14,0xf5085050a90f5aa,0x5952c90fb90f896,0xa24524850d90f092,0x5d90f20b90f505a,0x90c90fa90f392542,0x825e90f839592590,0x21595f90f3212020,0x2f9690632390a0f,0x9021092169161092,0xa0f0251a0f434328,0x20963a0f4202f962,0x2010107a68209014,0x160100a6021010d9,0x3212896201202490,0xf96325952fa3962,0x5a0f0925234a0f06,0x20916a0f59610962,0x2169161092126821,0x5924907a8210915,0x3202028982024959,0xf93397a0f239592,0x96209234958a0f06,0x7a6020900959a0f5,0x8202495905924959,0xa0f2395923250896,0x95ba0f060526339a,0x95ca0f596209234,0x349206490602090,0x914691626209252,0xf060424902501814,0x9232908202452da0,0xf0685fa0f4ea0f33,0xf092025230290b0,0x500902b0f464521b,0x20484024526da0f0,0x6452621b0f092524,0x4b0f03200923b0f4,0xb0f2954ea0f35296,0x9064902908203235,0x6906352542a43024,0x201010a6102f92f9,0x2159203128920101,0x157b0f0632396b0f,0x1610928b0f092023,99372074490043151,0x2032189620101201,0xf0925239ab0f2159,0x92bb0f16152628b0,0x610315cb0f062810,0x2464694090101201,0x820490725290825,0x29db0f5962092129,0x5909200920490709,0x498192908296eb0f,0x482167a49049d920,0xd9da0f269259020,0x700a600a00a202d9,0x9252908206249620,0xff90f5925935328,0x52392a1592633aea,0xf0a0f4924959302,0xf7a0f2fb0f492a1a,0x9e90f233a6b0ffa0,0x49692082f9051606,0x8a0f213d4a0f0c0f,0xf20903a7b0f0b0f,0x593c0f09592c0f1c,0x98b0f1b0f25a0f09,0x4a25952091626920,0xb6a0f4c0f4969259,0xf9b0f2b0f9a0f2c,0x59095c0f8585d9db,0x3959820a80956c0f,0x5839590985c0f392,0x593a259820596982,0x2098249323249393,0x8c0f09597c0f0921,0x340890824a2494a2,0xf76343059c0f430,0xbc0f464093030ac,0x1319310108903409,0x9dc0f013039cc0f3,0x9ec0f10901030f96,206436380822]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := az stop_W 175 [0x1059709486e25107,0xf41f325107486e25,0x4d07432510051f74,0x154d083e748c3255,0x843251151f07435,0xfee879e4325154d,0x2510fee74325154d,0xa8ea4325154d0843,0x154d084325154d05,0x9425154d07094325,0xd088425154d05970,0xfe32510874325154,0x51f743251f251070,0x4325fcd074325103,0x1f74451f325107ac,0x251fcd0843251055,0x43251fcd00a842a3,0xcd087093251fcd07,0x4322c4a07b73251f,0xb64d74322cc907b7,0x32507b03d7432507,0x7b884322c507b884,0x2507b8ad748c3250,0xa8ac43254a07b843,0xc907b8ac432507b8,0x43492507b8ac4325,0x1d7ac432507b88ac,0x651f5107432507b7,0x84325107b72d8432,0x51f07ea4324a107b,0x432510a9e7432517,0xa8a8487d325107b8,0x510851f7432107b5,0x7b8cb325107b7432,0x7a5107b74327a510,0xf07432951f510732,0x107b25d843251a51,0x7432510b51f74325,0x5107b8432510c51f,0xd51f325107440d32,0x7b743251e51f074,0x32510f51f743d951,0x107b74323c107b74,0x432510c8d88432fa,0xd07b88432510c8d7,0x32e9107b88432567,0x7b88432e9107b74,0x432f9107b7432f91,0x25a9077432a90296,0x1974325a9079743,0x4325a908974325a9,0x2a905a6432a900a6,0xaa7432ab5a90743,0x432ca5a9074325a9,0x25a9074325a90eb7,0x97094325a9074349,0x325a90874325a905,0xe4d74349250e4d74,0x250e4d5970943250,0x29743250e4d8743,0x741b25107741b321,0x251019841b251079,0xa741b32100a741b3,0xb2ab510741b32105,0x510741b2510aa741,0x741b25108741b492,0x51010e741fe32510,0x99842a3210997432,0x510c3e74325109dd,0x974b432510998432,0x4b3251064b325109,0x2b9974325102b998,0xb64325102b732510,0x4321099297325102,0x1099797425107997,0x9843251019998425,0x2c10997432510998,0xc8ac432510998432,0x321099743251099f,0xaa842ab510997ea4,0x51099aa743251099,0xeb8432ca51099842,0x9251099743251099,0x9880943251099844,0x4251099874325109,0x51078f1d43210297,0x1d32510197f1d432,0x5107f1d432100a7f,0x43251020e7432fe2,0x325107ea432104c7,0x97432510e3e7447d,0x251074c8432104c2,0x4c74325104c79843,0x25104c8973251019,0x104c84322c104c73,0x325104cec848c325,0x2106742a32104c74,0x7432c0d1067443d3,0xc2d1067c3d432106,0x9797432176297432,0x4321196297432162,0x1062984321629897,0x7432106298809432,0x1629aa7432ab1629,0xeb7432ca16297432,0x3492162974321629,0x2959709432162974,0x6743216298743216,0x4351066974325b90,0x2107684325119768,0x6843210765a8ea43,0x3210679809425107,0x984321065a798ea4,0x256a067094251067,0x412d325106843]
theorem stop_l_7_1 : ae true stop_T 7 stop_d_7_1 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1629 [0x925018329352543,0x60d5034146916152,0x81fc0f0560d50535,0x3910102a15150d0f,0x109301d0f310fc0f,0x1091092169161090,0xd0f0119121417910,0xf3090fa391417b2,0x309300d0f393053d,0x4d0f30353503930,0x5290820092981093,0x1357092969464092,0x910f930f96906343,0x10308b131302040a,0xb010931510913930,0x36d0f4b5d0f04b04,0xea4b030d90303030,0xea3634b6d0f7d0f3,0xf019d0f3068d0f3,0xf9384b8306ad0f8d,0x4bcd0f34bbd0f383,0xf0918dd0f609399,0x47a36093fd0f4bed,0x1191405311912040,0xa90e0f4b12145d0f,0x90d960120a90a94b,0x121ca1e0f0d9120d,0xa619321e0f0e0f53,0x2b8a060604b01201,0x86534b1717163030,0x864b814170e90606,0x32123d3070700a06,0x150ea16532e0f161,0x964b192099603030,0x33e0f202d0f21941,0x7930939140532908,0xf23bcc0f139c0f4,0x969067933933933d,0x30301b4e0f06830f,0xf030309b695e0f0,0xf0091241437e0f6e,0xa1ae0f699e0f68e0,0x523ad0f090092092,0xb96b96e0f1be0f6,0xb9ce0f1b96b91214,0xb96b96b91214d0f2,0x1464abe0f07e0f26,0x1204a69de0f04a12,0xee0f6694add0f04a,0xaa59305633d5fe0f,0x5050606901f0faa0,0xf0533d021202f0f,0x90620354f0f0aa3f,0x1695f0f363020256,0x2136f0f13f0f3216,0x252327f0f5256926,0xaaf0f9f0f66943d6,0xbf0f0206026f0f01,0x9369df0f53d621a2,0x952199216324f0f9,0x5216916251010104,0x63151021bf0f4952,0x2606902012321691,0x28a198a25ef0f321,0x690632525ff0f216,0x169162001f023150,0x91010182e9215912,0x119039101f191193,0x10910790f96904b8,0x501010901916914b,0x201f1043040a9604,0x254035301f0a910,85948832869421609,0x73d63d428401f205,0x691a9290296301f2,0x94701f29029a9154,0x626021202e921416,0x1f801f8502141451,0xf0150ba93d083d90,0x318e91015081c01,0xf01f0ba0e01f1a3d,0x1f708a081011f01a,0x1f111f08e9a3d0c0,0xa3011f411f311f21,0x711f611f02b511f8,0x801f3a298a2788a3,0xd01811fe9ba0a3d1,0x1dc0e9901f083aa3,0x6152570108e9911f,0x11fb11f0a11f1021,0xe11f801f18d11f1c,0xf1021f010f11f1e9,0xf11f1e9221f18121,0x1fe90dc01321fe98,0xdc0901fe981dc142,0xf301a60ba0ba0501,0xd01a321fa11f8511,0x21f10611f30585b3,0x8711f205810c3d86,0xba8921f13130821f,0xb21f1aba0a21f210,0x58d21fb11f30c21f,0x1fba8ba421fc11f8,0xb0d11f3f21f849e2,0x231f01a131f031fa,0xfe01f16130ba0279,0xd3d331fbae11f811,0xfba1abe3d821fc3d,0x3d1207a181050631,0xf1083d11a170d108,0x1f10ba171711a211,0x181069013831f073,0x1a931f0ba01f11f3,0x191093d1210ba191,0xa011f93d169a31f1,0x1f7f21fd21fb3d13,0x717934307363dbb3,0x13c31f13130c9121,0x31f04de31f72f3d7,0x2141462c9021826c,0x9041f41913519131,0x915068242141f02c,0xf313991270f19081,0x9040996b7036b241,0xb99341f041f01279,0x1990206b12019916,0x14d99119141f1510,0x541f992919519101,0x821641f369899319,0x1906019916b1193,0xf14d6b34d24d0193,0x9241f05036b13541,0x1f0ee0f7a0310d96,0x1301544d87a698b3,0xf0a060ea6935190,0x690100a1069010fe,0x56033d5060c9050,0x6069080d5170c1d5,0xd5a6910150407150,0x7190d50405616144,0x97504d1d75196769,0x3930360a0d751971,0xe1d790d80df41f40,0xd010251f4601f1d5,0xa0d10b3d4095902,0x7549514494101049,0x1560150449717449,0x45919451f4643140,0x410707560170512d,0x4b60610101404591,0x501630496341f305,0xd01621f201f02f0f,0xa193f0fc95a105c1,0x793c3d54dc9651f5,0xfc901190b0d131db,0x96301f4f0f260951,0x4d80da51f3039319,0x21190821f1316505,0xc51f40392020b51f,0x561921f214b61650,0xa20392161649651f,94574923]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := az stop_W 161 [0x960a842a32101968,0x9325101968432101,0x25106843da510670,0x842a3210689846c3,0x688984321060a89,0xd74320dd10673251,0x286d106743210664,0x106843210603d743,0x322c10688434922c,0x24e074325103fe74,0x7435153d06743251,0x3d51067432510f3e,0x7432510671d8438,0xd32510684325104e,0x67473d321067456,0xcd4321067432f5d1,0x6c1d8432a5d1067c,0x106c1d5980943210,0x6aa8432105b67432,0xa32ca106842a3210,0x6842a32106eb842,0xa32106880942a321,0xdcd742ed32106742,0x4321080d67432106,0xb321066cb4321067,0x7a10664327a1067c,0xa84321060aaa832,0x1060aeb8432ca106,0x88094321060a8432,0x21011d674321060a,0x25d7434fe2106743,0x43210d0d67432106,0x4d1067440d321067,0xd7435fe25107432d,0x14e25107432510ad,0xdd7493d325106843,0x1d3251068432510b,0xc5d746fe3251074e,0x4325101a68432510,0xd951067432511a67,0x5c743251013d743,0x7432510396843251,0x3210297434921029,0x9874321029597094,0x432a910997432102,0xfd1067432a9104c7,0x67432106b3d7432f,0x2106b5d743200e10,0x68843492a9106843,0x432a90996432a910,0x9034d67432a904c6,0x797432a90767432a,0x32a901967432a906,0x3e067432a9068974,0x32a9ffd067432a9d,0xe067432a906b3d74,0x2a906b5d7432a900,0x6aa7432aba906743,0x432caa9067432a90,0x2a9067432a906eb7,0x9709432a90674349,0x32a90687432a9065,0xe4d74349206e4d74,0x206e4d5970943206,0x106743206e4d8743,0x4321082e67478d32,0x3fd67061f4321067,0x9432106cdd843210,0x997432106cdd5980,0x1b32104c741b3210,0x10679741b2107674,0x841b3210196841b2,0x32106841b3210689,0x61f1b32106848c1b,0xfc8ac41b32106841,0xb2ab106741b32106,0xaa741b32106aa841,0x2106261f841b2106,0x841b32ca106841b3,0x92106741b32106eb,0x80941b32106841b4,0xb21068741b321068,0x106841fe32106741,0xd4321067fad41b32,0xe8432106361f7fa,0x10610e741b321061,0x74321069dd998432,0x2106998432106c3e,0x674b321069974b43,0x74b3210664b43210,0x2b6998432106461f,0x732102b699743210,0x32102b66432102b6,0x76997f1d43210997,0x9842106997974210,0x699898432101969,0x8ac4321069984321,0x10699743210699fc,0x743210699aa842ab,0xa1069984210699aa,0x743210699eb8432c,0x2106998449210699,0x8743210699880943,69273241]
theorem stop_l_7_2 : ae true stop_T 7 stop_d_7_2 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1925 [0x130c0d360a914d60,0x86c31f6f0f06135a,0x554d90d0e51f7930,0x51b21f2157f0f497,0x921061ff51fd1d49,0xf161f4ba20c21f20,0x1ff51fa906060261,0x203361f541f06016,0x461f30261f061f1a,0xdd21f2092561f02,0x661fd98d91307a0a,0x1ffb8fb41313761f,0xa13131300a16d964,0x1f1960861f3ea19e,0xfa61f38961f3eae2,0x21f09c61f3169b61,0x211a491a961f1e9f,0x612049a903861a1,0x9499910496105616,0x1f21561969919209,0x2d61f1616496113,0xb5796231f409206,0xe61f403921617921,0x71fd970d6060f61f,0x13371f271f1171f0,0x3ea160471f1307a0,0x1f10571f10a16131,0x1671f3471f271f67,0x71f0515871f771f3,0x34d060371fa71f19,0x71fc0d0a9130a90b,0xf0c71f510683d06b,0x81ff71fe71f06d71,0x93d06181fe930a90,0x306015324d010153,0x3101a0f3d43d8060,0x12b381f281f31960,0x2b38a618a64d3053,0x383838681f581f30,0x8a2b3881f781f2b0,0x1204d19f0f21664d,0x1f01981f01e9e31f,0x74d1013186153546,0x81fe9af0f6e96e90,0xf01c81f018401fb,0x74d1818618610d6,0xf021781f7a01d60f,0x1f17bf0f381f1d81,0x2174d3213f81f0e8,0x91f8a1a191f0091f,0x530b3e3d162164d2,0x5d3d10180b0d3131,0x6631f1413153391f,0x2d09963d1953d319,0x51f951f194190192,0x3535190691f591fb,0xdf0f801915151d0d,0x91d70f13158273d0,0xb71f1a10211a290a,0x12a392291db49db1,0x5b60610891f791f4,0x20921c71f9902199,0x1fd71f991f40831f,0x56042150206060f8,0x41f198a201515192,0x1f3e51fc51fa51ff,0x1d360563934319e7,0xf219ef0f21943a6e,0x3c91f6319b91fa91,0x19871f3919339319,0xfff0f494091ff71f,0xdf1d4931931f2101,0x505201191f081f12,0x1f1b083019015060,0x16151525401190a7,0xf561f1251fb91e92,0xe9291f181f1b9b61,0x31f701f09001f461,0x434089002d15060a,0x964c0430549a4343,0x901040965c47070f,0xa1ff91f8581a340,0x1a1fab8ab8ab81a0,0x8993993992a1f849,0xb03a1f399399369,0x4a1fd98d91304958,0x8fb41313d90b761f,0x13693160d93a1ffb,0x3ea69319ea131313,0x91ea1a1f19605a1f,0x7a1f3053086a1f34,0x99a1f31535698a1f,0xd0606a1f1e92a1f0,0xa1f1a05aa1fab543,0xfea1fda1f84d069b,0xf2b1f1b1f0b1ffa1,0x5b1f4b1f01aab3b1,0xab1a8b1f7b1f6b1f,0xfbb1fab1fab9b1f0,0x1f1aeb1f0db1fcb1,0xf02c1f1c1f0c1ffb,0x16c1f5c1f4c1f3c1,0x4d151935153d1936,0xf993697c1f191198,0xbc1fac1f39c1f8c1,0xc1fdc1fcc1f39931,0x56131991991fc1fe,0xd1f30533b1f00d,0x1f4b1f0533d06069,0x5052d1f1d1f00b8c,0x1f05350f01303d1f,0xf06943d0355d1f4d,0xf5b1f050315030d1,0x5161691356d1f9c1,0xd1f30b3ac1f6b1f1,0x3d191354d1f31317,0x9d1f38d1f5353695,0x53bc1f7b1f195190,0xf1518b1f496ad1f3,0xd1f4910cd1f15bd1,0xf9b1f07a0690151d,0x1f0313049500bcc1,0x1f5fd1f0d1ffb5ed,0x1495102e1f1e1f0e,0xfbb1fab1ffbd9613,0xdd1f6d1f5d1f0dc1,0xb1f10a169160300b,0x35313131313ec1fc,0x1979603e1f315369,0x1f349313fc1fdb1f,0x104901eb1f04904e,0xf1515495695e1f10,0x1f15104900c1ffb1,0xe1f15106e1f4951c,0xc1f15108e1f13697,0x3c1f84d069080132,0x3959101019e1f301,0xfae1f38a194c1f8a,0x30535ce1f3135be1,0x380315369de1f01,0xf31fe1f0169ee1f1,0xc1fe9091591310f1,0x104e1fad1f16c1f5,0x3919393101010808,0x2f1f19151f1f7919,0xf9693f1f08119039,0x9694f1f10910790,0x1091091091090191,0x171f5f1fd970d410,0x7a0b0137f1f6f1f1,0x8f1f7a5b07a1305b,0xa10a13135b13170,0x1f0a109f1f10a0b1,0xaf1f38f1f6f1f1af,0x1f0515cf1fbf1f31,0x8507f1f15ef1f1df,0xd42d032d002fff1f,0x6c0193019063d410,0x2f6b34d602f502f,0x502f0303013802f7,0x35a02f0a910902f1,0x2f4035602f015010,0xa02f3131a9b02f70,0xc02fa9063d131c0d,0x2f802f0322d0d02f,0x12ffb0830894d3e0,0x12f3212f0a9112f0,0x90412f1010101793,0x41691a91691032da,0x70d412f01a932d1,0x12f0612f510512f1,0x12f01010101812f7,0xe9301a9b12fa12f9,0xd12f1042de93c12f,0x10e02f142de94169,0x2f912f010d101530,0xd194101a9f12fe1,0x153535b313537c31,0x19030306901536c0,0x915357c08c10c12f,0x1f1122f0594d1411,0xd0184d80e91018ba,0xf10d0322fda1f1a4,99693825867576354,0xf80e9a4d0122f2b8,0x922f822f722f0ea1,0x3197622fb22fa22f,0x5b312bc22f35281f,0x8ae22fd22f305353,0xf22f02b3511f8a01,0x838232f132f3032f,0x2f432f332f2b0383,0xfd22f8a632f2b353,0x1f308a31536c0e22,0x32ffa1f52da4d0ff,0x1dc88aa4d002f018,0x8c10100b1f80932f,0xff1f1b1ff91fa11f,0x3153981f51e9a32f,0x32f1c32fb32f8101,0xa1f321fe32fe90d,0xf1f32f01002f2b1f,0x10dc018d32f18042,0x22f1f3d701dc81dc,0xc52d10da32f832f3,0x42f342f242f142f8,0x542f10d1abbae3d4,0x4b1f80f22f305050,0x742f1a642f10142f,0x5b1f80032f305010,0xf0e3d135a130242f,0x42f18842f342f6b1,0xfa42f1aba0942f37,0x42f7b1fb32f30b42,0xd42fab0c32fc42f4,0xf0179f42f01ae42f,0x1f4901050ab13052,0xb1f1332f07a101eb,0x32d11a170d1032df,0x810c1f491a922f10,0xf1c1f1c22f51152f,0x13452f0352f10252,0x13c1f80106902c1f,0x10d04c1f1d32f310,0x52d8a11a652f552f,0x119042d5c1f1d22f,0x2f622f42d752f169,0x42f6c1f2a1fb3de2,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := az stop_W 166 [0x10768f1d432104c7,0xd432106798f1d432,0x897f1d32101967f1,0x2fe21067f1d32106,0x106743210620e743,0x432106e3e7447d32,0x64c79843210764c8,0x732101964c743210,0x21064c8321064c89,0x74321064cec848c3,0x32b9076743217679,0x1076697432b90664,0x106b674310669643,0x67cc43210768432,0x43210655d7cc4321,0x1063a743210763a8,0x768432119767432,0x7094210767094321,0x3210768842107659,0xd74321067960d84,0x9d43210674321066,0x7d74321067977d86,0x15d3210674321067,0x6797094321067984,0x4210679597094210,0x1968974321068798,0x664326a019674321,0x412d3210674326a0,0x10196743210670d7,0x8973210196870932,0x843da106643da106,0x32106746c3210689,0x74381d210689846c,0x21068984381d2106,0x9809321068974349,0x2106889743210688,0x106884321063fe73,0x749ad32106748c32,0x124e0674321068ad,0x106743153d066432,0x43237d106719d432,0x6f3e7432106ec88,0x684383d10664321,0x43210688ac434921,0x71d7431dd21067ac,0x432104e067432106,0x79d067456d321067,0x67435fe210674321,0x2106f4d7aad43210,0xd6709432ab106843,0x7d432106743210ad,0x6aa84a2d3210672,0x32106aa598094321,0x210674314e210674,0x843210665d7493d3,0x10659809432ca106,0x743210bdd67432ca,0x6d210674e1d32106,0x2d746fe321067434,0x4921065974321069,0x2106874321065974,0x2106843210687349,0x934921067094349,0x6c5d70944921067,0xa67432101a674321,0x743211a660943211,0xd9106809432161ad,0x60943d9106709432,0x4310630d743d9106,0x688093210659709,0x7094210687094321,89341105631477081,0x5974321013d64321,0x21031d67432107fe,0x67432d8d10659843,0x943210674349210,0x685974321068598,0x5c87421068597321,0xc6432105c6743210,0x4321010d87432105,0x1039674321039688,0x743267d10688432,0x10661f7432561f51,0x7094296e51074325,0x761f74296e51059,0x4861f32510743251,0x6e5970942510a6e7,0x961f32510742510a,0x5107432510a61f74,0x2b6e510870932b6e,0x51074b61f3251073,0x251088fe743c61f2,0x5107432510d61f73,0xd92dd5107432e61f,0x107432f61f510743,0x3d251077432071f5,0x198443d251079744,0x324a107443d32510,0x7443d32c9107443d,0x5109fe74c6e32510,0x79742c0d51077432,0xd51019842c0d510,0x432c0d510898432c,0x8a7432c0d10f0d7,0x2c0d10ba7432c0d1,67]
theorem stop_l_7_3 : ae true stop_T 7 stop_d_7_3 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1608 [0xb793142f71351913,0xf3d30b0d852f131d,0x3342f1313242f031,0x2f1975319135852f,0x8c10180952f35344,0x542f1413153391f5,0xfb52fa52f194952f,0x9c52f5190691f591,0xc1915151d0d35351,0x1907c1f80191586,0xa52f0c901191270f,0xd52f502f8c1f134d,0x52f6b1190e52f199,0x510151602f9c1f0b,0x2f1ac1f31991c52f,0x1911999e52f11970,0x9bc1f3199994d195,0xf52f1193831802f1,0x50e0d50ec503199,0xf0580362f30262f5,0xf305562f0b635462,0x60f5662f30535d52,0xf81762f0262f505b,0xd1fc1d55b962f862,0x62f051642f902f03,0x9310105b1890b01a,0x30f0db62f10762f3,0x907c0130399c3197,0xf030305b10f90b36,0xf0109362fec39e62,0x10930969072f1f62,0xb0d5ac0d10109109,0xf742fa02f54d1fc9,0xfec9c3f0de52f852,0x62f3b62f862f5462,0xc372f3272f5172ff,0x2f39d4dc4d3b4d5e,0x2ff0db4de0d090a6,0xd872f3039380d077,0x33930930962f39e0,0x3535972f03935c4d,0x2fec390a72f3f930,0x4d0e4d3d4d010966,0x6917c10ec35d72ff,0x9ec1413090b1091,0xd0930f9e72f06901,0xb139c39190082f05,0x1010890193400935,0xe0d0182f05de0d39,0x9282f30393439303,0xf039101035382f03,0x5315d19513f4d482,0x135172f313151313,0x842fb02f1682f0b6,0x393413150b272f5,0x31399c372f782f3,0xd010530f969882f,0xc4db4d30982f7939,0x1351015a82f13935,0x351909d4d0109109,0x82f35197c82fb82f,0x2fc02f18d1fd1d5d,0x3b82f091315b5a4,0xf099d1f409e82f19,0xf22d25d69b42fd02,0x50309292f192f092,0x309309c82f8915d1,0x18903010508915d0,0x939319753031909,0x9103119392f10903,0x2f592f492f8d82f0,0xf09a0d3562d94d69,0x491a6c42fe02fad1,0x892f491a380b6138,0x9992f19388916835,0x2f00b083f9360f96,0x51050b160130a9f5,0x61303919613050b1,0x1090a92f39013091,0x90b6312f19049996,0x12f150b6199012f1,0xf09891315b5e42f1,0x9150890091819b92,0x12fe92fd92fc92f1,0xb400930969f92f3,0xf10b63f42f212f09,0x90b4791791579052,0x31391a2f0a2f7903,0x101a91010790f905,0x40130913015b1313,0x91a151092a2f0091,0x107a1a1412f5e1f4,0x891891891313f913,0x2f3913a2f33a2f10,0x52f1715a2f89514a,0x6e1f410512f49db2,0xf396a2f512f15b39,0x1395b395b8a2f7a2,0x959a2f10530f9013,0x499913391aa2f51f,0x812f1991612f7e1f,0x52f712f098e1f410,0x189309ba2f812f04,0x530103150895b890,0x2f03010090890101,0x30f9696c19035ca,0x9141309698c10151,0xea2f8910da2f1010,0xf0b2fe70ffa2f010,0x31313b2f2b2f01b2,0x951906194b2f3131,0xf198a11901515351,0x2f912f19ae1f3f41,0x3e1d63982f282f87,0x5df0d39309390b79,0x96b2f5b2f3531930,0x31935dfa2f7b2f33,0x9be1f3196c91f37c,0xf19cf1f39191f1f3,0xab2f9b2f3552fa12,0x39cb2ff0d339bb2f,0x2f4a2f392a2f3393,0xc3435d3da2f3939a,0x93039db2f3393199,0xf3194391395b2f30,0x3130b2f39db2f6b2,0x1fce1f499a12df1d,0x2f3b31652fb12f2f,0xb339339493182f77,0xb2f31945b3391315,0x308a030931b2f397,0x935d019eb2f30305,0x314531310310910,0x3ca2f0fb2f1b369,0x1b03f1f80de1f303,0x130150530190ef1f,0xc2f1b0830607c010,0x82f972f01b319300,0xf5a2f1b038383833,0xc2f19ca2f01b3aa2,0x108a319b36c2c2f1,0xb2f03030f9060690,0x9c3194101089051f,0xfea2f0130395b339,0xf4c2f0303c2f11c2,0x2f13035c2f0e93b2,0x169131312c2f194b,0x2f1b917c2f6c2fb9,0x251f5c2f492f14eb,0xf14f1fb9ee1f8a1f,0x31535601e952dc12,0x68c2fb97c592f1e9,0xf52dac2f1b99c2f1,0x482fa72fb91e9e32,0xf692f392fb9a82f1,0x91b91b92fa92f892,0x10c08c3c2feb2f1b,0xf1062d1411914a49,0x109109413100c6c2,0xf0902d1c607c690c,0x2f091752fd12ffe1,0x31f4d09030905bdc,0x1401809151497c2f,0x3434091546916109,0x4691610910750354,0x6854392325018141,0x730f930769063437,0x9409010945151574,0x4648125290829646,0x4343434320290809,0x409030760690349a,0x35c9050342046469,0x6030140d92420d90,0x12521ca1245d0202,0x50c9860146905202,0x44d3404860405903,0xd2f3fc2f4040401,0x2d2f68161d2f07a0,73268359643291664]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := az stop_W 184 [0x109bd7432afe5107,0x432cac0d51084325,0x197432c0d510eb8,0xd4324a107c3d3251,0x5107c3d3251087c3,0x43251054e743bfe2,0x1089732c2d510197,0x2c2d10f0d732c2d5,0x8a7432c2d10ba743,0xfe325107432c2d10,0x5107432510dfe74c,0x2c2d510870932c2d,0x3a29843510692973,0x9425107298432510,0x29843256a0192980,0x192984321019b4d,0x21019298a84324a1,0x98432c9101929843,0x1929880932510192,0x843da51029732510,0x8a8984324a102989,0x5102988984321029,0x297474d321029732,0x4321029743266d10,0x974323ed1029708d,0xa7d297449d32102,0x74ed432102974321,0x4d2974321018d29,0x5ed4321029743210,0x102984321072d297,0x4a1029eb8432ca4a,0x974321050d297432,0x3210297e8d432102,0x432ca10298a8487d,0xd29743210298aeb8,0x4d321029743210a1,0xaa84321051d29748,0xc910297432c91029,0x7432c91029880932,93776741890327192,0x74d3d32102974321,0x9aaba84396d21029,0x9321029ba7432102,0x8ba743210298ba80,0x43efe25107321029,0x510298432510ffe7,0x3000f251074a2d32,0x5107432510100f74,0x3293e51074200f32,0x2974325101a2984,0x432510c6d743d951,0x39298432510b2d7,0x32c0dd6e10743251,0x297432c2dd6e1074,0x29271f7432171f10,0x32371f1029743210,0x2974321029bae74,0x571f2974471f321,0x671f432102974321,0xd10743210771f297,0x32c2d107443d32c0,0x7443d2107297443d,0x19298443d2102979,0x21029898443d3210,0x3d32ca10298443d3,0x8443d321029eb844,0x297443dc6e321029,0x432102974c6e3210,0x3d32102944e8871f,0xfe7432102944e744,0x32c0d10743210299,0x742c0d107297c3d4,0x1929842c0d102979,0xd1029898432c0d10,0x432afe10297432c0,0x71f7971f43210297,0x109bd2974321029a,0x432cac0d10298432,0x107432c0d1029eb8,0x1019297c3d432c2d,0x3d321029897c3d32,0x97c3d4321029aa8c,0x10298809c3d32102,0x3d32102987c3d432,0x54e743bfe210297c,0x2d10192984321029,0x32c2d1019297432c,0x29732c2d1029897,0x21029dfe74cfe321,0x7432c2d1029aa843,0x29880932c2d1029,0xc2d102987432c2d1,0x7297432172979732,0x7432b90296432b90,0x1069296431076929,0x7298432106b29743,0xc43210297cc43210,0xa298432102955d7c,0x32103a2974321073,0x7297094321072984,0x4210729597094210,0x2960d74321072988,0x69d4321029743210,0x10297432102977d7,0x9421029797415d32,0x9897421029795970,0x26a0192974321192,0x6b2984326a029643,0x2d32102974321019,0x743210192960d841,0x192984321070d29,0x9321019297434921,0x2987432101929880,0x3da1029897321019,0x2989843da102964,0x46c321029746c321,0x2974381d21029898,0x210298984381d210,0x8093210298974349,0x2988974321029889,0x749ad32102973210,0x3d029643210298ad,0x719d432102974315,0xd1029643237d1029,0xac43492102984383,0x971d7431dd210297,0x56d3210297432102,0xc298432179d02974,0xfe2102974349210f,1086]
theorem stop_l_7_4 : ae true stop_T 7 stop_d_7_4 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1413 [0x1469591904010ca8,0x71704501590d2f14,0x265d19605030304,0x9695902629020264,0x710500a06172902,0x306030300a0700a,0x82959040175d0303,0x590107086707690,0x509a05904610174,0xda05c1d09a0da01,0x131580d0104040da,0x799537313685d513,0x8d2f34860200a85d,0x7990a63d96120d30,0x57fc2f27510590d0,0x2bd2fad2f75d1d7,0xd2fcd2f30ad2f404,0x2f045a0d0bd2f40d,0x59301a043040a9ed,0x7351d2f71590590,0xa070a90409961593,0x9940417434370701,0x7a4086909904fd2f,0x202165d474341034,0x2f8d2f04590e2f54,0xd90c9069404704cd,0x5d2d2f71590320d0,0x2f520dca14304737,0x7474049a59a3531e,0x369402e2f79a59a,0x7045d74040700a7,0x3070707070670787,0x404647406060402,0x55d4d2f030ea3069,0xca79a58043045904,0x4306307043e2f034,0x950d9040403060ca,0x129047a0249a07a2,0xa2950ea40401212,0x295020700a700a0,0x19037074559451f,0xf1d74591e1d04056,0x690502507459312d,0x6905590707070707,0x5040104040404024,0x4e2f050859002d9a,0x5860590305030359,0x505590590593059,0x140a904034a9ed2f,0x6047375340993636,0x1a6070a9034e2f73,0x41749a734374079a,0x99049964fd2f9945,0x7064c0305e2f4060,0x3504050350d90c90,0x6e2f403020dd9604,0x4059a709a77e2f03,0x520dca10308e2f43,0x74049a59a3531e2f,0xfca4030549a43704,0x2f73704734c705e2,0xf060ca45905c435e,0xc90c904ae2f5c9e2,0x4d4037a404035860,0xf40404be2f348604,0x8ca0ca0de2f30ce2,0xc04549a4343409a5,0x9e2f5915c4070734,0xe2fbe2f04590e2f5,0x5a06030479a4704d,0x737053037053030,0xca606303ee2f046,0xc034ca79a5804064,0xa63404ae2f034595,0xafe2f7030307990,0x740400a030707050,0x70707070670784c,0x4740606040430707,0x2f50504050404640,0x356563581f2f300f,0x2f850f2f85059305,0xc1d59a4f2f3f2f2f,0xf5f2f059a0da0da0,0x30300909a08966f2,0x3973730902f2f39,0x709a7f9636069043,0x403f2f1f2f093c90,74693574162641648,0x2f39303009009309,0x380d05af2f40905f,0x39309304f2f39340,0x93c90303535bf2f0,0x946469406f2f095,0xcf2f060341040964,0x8903749a43940f9,0x2f05430345430343,0x1d35375703035df,0xff2f5fe2f3185d36,0x565656003f353593,0x303f53a5d593103f,0xd343943438ff2f09,0x30959053c5d05ab5,0xf30f930f906603f0,0xd0309a5d3489103,0xa703f30939303039,0x1d30959c5d50095,0x9009d5d903f0803f,0x3f0901d103b03f0,0x3d03fc03f7570300,0x6e2f7d1d5e03f357,89859803876544047,0x9409113f703c03f4,0x89450309213f4640,0x405089030934d03f,0x5303709f03f89030,0xf013f40309573737,0x3f0901d001d7313,0xd3572d513f413f0e,0x9713f638896109a0,0x569a56564f9360f,0x961593039636593,0xf593813f9a565604,0xf474508900989813,0x3096094054096913,0x790f90793394394,0xf49a0d9040537909,277011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := az stop_W 181 [0x9f4d7aad43210297,0x3210ffe297432102,0x29727d432102974,0x921029aa84a2d321,0x74321029aa598434,0x1029743000f21029,0x32102965d7493d32,0x98843492ca102984,72324325518909698,0x74e1d32102974321,0x29eb84346d21029,0x3210298eb8434921,0x2d74200f32102974,0x29300f843210299,0x4921029597434921,0x2987434921029884,0x4349210298349210,0x2970934921029709,0x93e1029709449210,0x297432101a297432,0x3d9102960943d910,0x5970943102930d74,0x4210298709321029,0x29743210c6d59709,0x3210c6d643210c6d,0xd29743210e5e5974,0x2102985984321031,0x8597321029859743,0x43210b2d87421029,0xb2d643210b2d297,0x988432101c874321,0x2103929743210392,0x597094e6e2510743,0x1f3251074e6e2510,0x7432510c71f74b7,0x51f8d0843251d71f,0xf8d0400f8e71f432,0x432510400f743251,0x8d070943251f8d08,0x51f8d0597094251f,0x8743251f8d08842,0x71f25107500f3251,0x7432510081f743f,0x10281f74181f3251,0x7093251f6e074325,0xf3251073251f6e08,0x743251481f074381,0x10bad7432511abad,0x432510581f743d95,0x100c8432510681f7,0x32515b0c742a324a,0xcd842a32c9100c84,0xc0a8a84325100cd,0xcb4325100c843210,0x5100c7cb325100c7,0x432100c0aba8327a,0x100c8432510ca1d7,0x5100c51d8484d325,0x809325c9100c8432,0x100c84d3d325100c,0x25100cba84396d25,0x8440d325100c8093,0x100c84325d4d100c,0x25100c5980934925,0x74323c100c598093,0x100c5984323c100c,0x8432fa100c7432fa,0x1390c7325100c859,0xc7432e9100c74325,0x926ed107432f9100,0x97094326ed107434,0x6ed10874326ed105,0xd743492107ed7432,0x7ed59709432107e,0x7432107ed874321,0xd25107420d254a1,0x7420d25108a742a2,0x925107420d25100a,0x9420d25107420d4,0x51087420d2510597,0x4600f325107420d2,0x81f10743251007e7,0xf20d25107420d257,0x20d2510981f74881,0x7420d2510a81f74,0xd25107420d25c91,0x7420d2510ba7ea42,0xf25107420d25105a,0x420d25107420d600,0x20d2510c81f7b81f,0xb07420d251007e74,0x25117e07432598d3,0xd8c4e432513b0843,0x10ddd7432513b0dd,0x74254a13b074325,0x513b08a742a2513b,0x3b0842513b00a742,0x2513b05a8ea43251,0x3b084492513b0743,0x942513b070943251,0x3b08842513b05970,0x642513b08743251,0x3b0d81f742598d3b,0x42e81f513b074251,0x91f742513b0f81f7,0x13b17e0742513b00,0xf7c4e42513b07425,0xb0ddd742513b0191,0x7425c913b0742513,0x13b0ba7ea42513b0,0x10742513b05a7425,0x325105a733d325c9,0x8733d3492510733d,0xf2510733d32510,0x7432510800f7437,0xa32510733d3254a1,0x733d325108a733d2,0x91f10733d325100a,0x2510391f733d3252,0x3d3700f2510733d3,0x733d32510800f73,0xf3251074325d7ddb,0x8432510a00f74900,0xdb00a842a3251db0,0x7325c91db0743251,62866660784]
theorem stop_l_7_5 : ae true stop_T 7 stop_d_7_5 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1427 [0x90104094749a7341,0x4f9710347a40400,0x9a89404049a89143,0x70704b13f8974789,0xf9749a43943970ea,0x97c13f9a70907070,0x94700a700a79a500,0x899a89048930940,0x50ca07d13f894345,0x90890ca0509a30,0xa030750503a5d089,0xf89e13f04504043c,0x731023f404040f13,0x4451f0223f7123f4,0x309c3e1d03740403,0x4345434374309396,0x3b374595b12df1d3,0x13f9a3599a34af2f,0x23f743434349a43e,0x6034154343405303,0x7037070323f3073,0x3769069070703507,0xdf2fbf2f09b37070,0x3f70b13f70383783,0x70734c523f423f32,0xf03030f906906070,0x3f4030704423ff13,0x3f623f704523f002,0x23f0464103723f22,0x413f803f41404598,0x34590404590723f,0x3f04a04045969069,0x4a513f313f903f70,0xfc13f4594a594a04,0x4591cb95c4040d13,0xc823f772dd5d41ca,0x3f090923f4143401,0x902d0c69401c6b0,0x4090409aa23f0940,0x3296935254309c5d,0x1414691610925018,0x908ac9310101018,72349035789717857,0x39195130305b23f1,0x691830c930350350,0x91610923a1200929,0x30f9690634341296,0x10913919301030f9,0x9139193218109315,0x3f215b34329c1931,0x9030f96906373b2,0xf021091092169161,0x1d204a9acd23fc23,0xa911da9ace23fa91,0xff23f7f23facc23f,0x230d1d23f1b15033,0xd020ac8282b212b,0x1ac1041861482b23,0xa033f1ac181ac10,0x2027150217174917,0xd0d22b02021133f5,0x233f021b04040521,0xc8284140d1b05e5d,0x1b19b81b240d020a,0xe5d819b102497e5d,0x9433f109109233f1,0xa1b91b921b910910,0xfa43140184a10214,0x1030533f76313053,0x9014091633f46109,0x13053fa319310108,0x33f1030f969733f0,0x4810109141309698,0xd92a92959933f041,0x3f10a33f24840154,0x32392543212048b3,0x9202029d33fc33f0,0x15043ff33f4e33f0,0x2620925250181409,0x4148140914691615,0x4014d9290a9933f0,0x48243f10143f248,0x2021321430101049,0x52fa432181591499,0x52029443f343f032,0x3f45543f2e33f092,0x60d0524091743f64,0x30560d0505843f20,0x210102a18960943f,0xf213052a3910fa39,0x1843f09352a0a43,0x9109216916109009,0xc0a9015490501010,92606575845431954,0x10b43f30105081a1,0x7921afc02c80c43f,0x913052adb2c12141,0x2c1499601d43f011,0xfa39215181050991,0x30fa3931052a3910,0xf085053fa32c3031,0xf3032a105f43fe43,0x10901092352a0053,0x5253f153f1093090,0x60d505101943f091,0x453f305349353f30,0x12a1515553f8560d,0x1d130a92c0a90180,0xf30fc505653f8a92,0xfc02c80853f10753,0x515953f81014901a,0x3130fa3931012a1,0xf05a53f853fa32c3,0x93032a105c53fb53,0x92ae53fd53f10930,0x31490101353f0910,0x512a13131db2c179,0x3f19901032a15490,0x912c453f991990f5,0x2199017010a1319,0x3f063f1092181299,0x610923a182109216,0x1010181409154691,0x3a0782021d9290a9,0x9017010a708263f7,0x3f10921812990219,0x1321521092463f36,0x30f9690635254313,0x2040a92563f30f9,0x3c048613131303c,0xc13130490151663f,4883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := az stop_W 165 [0xdb05a73251db0ba7,0x7349251db073251,0x51db0597093251db,0xddb063251db08732,0x251db0491f7325d7,0x1f732591f51db073,0xb0791f73251db069,0x3251db17e073251d,0x7e7900f3251db07,0x1db0a00f73251db0,0xb073254a1db07325,0x251db08a72a3251d,0xf51073251db00a73,0x3251991f07432891,0x91f7432515b42d74,0x2510b91f7432510a,0x2d7cb3251042d743,0xc91f5107327a5104,0x74325142da1d7432,0xe91f743251d91f0,0x432510f91f743251,0x107440d3251042d8,0x511a1f0740a1f325,0xd74325102a1f7432,0xa1042d74323c1042,0x74325103a1f7432f,0x1042d7432513942d,0x432f91042d7432e9,0x777d8432510760d8,0x4325b90797432510,0x3a7984351069797,0x4325119779843251,0x9779709425107798,0x7432579a7974325b,0x1769798430b51779,0x9843517697974325,0x25177974325173a7,0x7974251779597094,0x43251060d7432517,0x510797415d325107,0x9742510795970942,0x5b9103a8435b9106,0xd74325b9035d7432,0xb9041e74325b9045,0x6430b5b90774325,0x25b907698430b5b9,0x697435b90769743,0x7435b906964325b9,0x25b90784325b906b,0xd7cc4325b907cc43,0xb9073a84325b9055,0x774325b903a74325,0xb901978490d325b9,0x74325b9078984325,0x7c1d8425b902d07,0xa4325b90784325b9,0x7aa84325b9075a8e,0x2ca5b90784325b90,0x784325b907eb843,0x425b9077094325b9,0x788425b90759709,0x74325b90774325b9,0x5b908974325b9019,0x74325f2db907432,0x25b908a743254ab9,0xba74325c9b90743,0x432ab5b9074325b9,0xa5b9074325b90aa7,0x74325b90eb7432c,0x4325b907434925b9,0x90874325b9059709,0x743251711e74325b,0x2510784354a1f107,0x3255a1f10782be43,0x27e8435106927e74,0x5035d9a74325103a,0xd7432e6d509a7432,0x45d9a7432509a97,0xa643507699a74325,0x32506b9a74350699,0x9a7cc4325079a84,0x32509a55d7cc4325,0xa9a74325073a9a84,0xa4325079a8432503,0x79a84325079a5a8e,0x9425079a70943250,0x79a88425079a5970,0x743254a09a743250,0x509a8a742a32509a,0x9a7432509a0a7432,0xa432509a74325c90,0x9a5a7432509aba7e,0x743492509a743250,0x509a59709432509a,0x4d7432509a87432,0x4325a4e077432517,0x25107843510790e7,0x325107edd86a1f43,0x5d7432e6d1035d74,0x1035d697430b5103,0x8ea43210735d8435,0xd51070942510735d,0x2e6d510698430be6,0x3a843e6d51069743,0x6d51078432e6d510,0x743251780d70942e,0x4e510774325a0e07,0x7709d43251078439,0x95d5107809d32510,1074]
theorem stop_l_7_6 : ae true stop_T 7 stop_d_7_6 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1589 [0x763f179319901013,0x518151013c319910,0x3153fa3c30301031,0x1090315963f863f0,0x3fb63f1531a63f09,0x5d493131501093c6,0xf63fe63f49d63f5f,0xf0a1663f00a5073f,0x13c1313030101173,0x73f1273f99199013,0x10101313c3199103,0x30102a151473f89,0x915153fa3c30301,0x673f1573f091a63f,0xf873f0301093773f,0x5a73f04910315973,0xa901303c0a9f63f,0x10b73f30104910a9,0x3c8073f01508c73f,0xa90a9105147a080,0x6020a921d050d012,0x5a73f563f933f0a9,0x1501d9a911d050d0,0x73f103a01a081010,0xf02b8a063050d08c,0x4d73f33ab43fa33,0xc73fe73f1e90683,72480913602097983,0x663f16910750100a,0x350d153215301703,0x2099199130ea1015,0x3f2194150d991519,0x8d0d763ff73f20d4,0x1393405363252501,0xf96906303fa39039,0xf01b083f0630f930,0x4863f33ae43fc33,0x3fd33f0169183f03,0x1091301963f33af4,0x9009109212a16916,0x63f1e33f20941010,0xf16b9109109283fa,0x53f053f1f33f2383,0xa1b91b9b63f063f1,0x3f043f0169483f04,0x3104ac63f163f125,0xa09ec109230c95aa,0x250250831d392096,0x216d806d31d01085,0x41d0252050204039,0x41d4e0d09016d392,0x4505026d58525852,0xd230204136d85850,0x85459a83f036d426,0x9161526209290584,0x4339232501814146,0x4950584984930485,0x9652525184915495,0xc83f4950b83f8094,0x49049e83f8d83f20,0x49093f0490f83f20,0x505293f2051d495,0x3f5493f393f851d5,0x60f8508e60f05859,0x793f693f05e60f8e,0x50505993f893f05,0x495c93f8b93fa93f,0x90495495d93f2495,0x9549e93f54954954,0x1a3f0a3f49f93f04,0x3f2a3f0f2f262f08,0x49849854a3f8493a,0xa3f7a3f6a3f5a3f0,0xaa3f490509a3f88,0x3f393f390308961d,0x325249620361d0a9,0x3f4905da3f06ca3f,0x300b3f23fa3f2ea,0x46d520b93f493f09,0xb3f03b3f62b3f052,0x2f055b3f23495494,0xf7b3f6b3f31f2f36,0x3f830300908098b3,0xaa6b3f32a3f5239b,0xfab3f5046d462f38,0x507b3f33a3f50bb3,0x588b3f304a3f5050,0x79495db3f0cb3f63,0xf205a3f693f6e83f,0x3f060c3f0fb3feb3,0xa3f793f093f6991c,0xf495492c3f054956,0x55c3f04c3f2503c3,0xc3f07a3f893f3949,0xf593f392057c3f26,0x5309c3f8c3f30c93,0x930ac3f383535053,0xd5050508a3f993f0,0xbc3f3635061d2051,0x506cc3f353205060,0x3fa3fec3f2dc3f52,0x49849fc3f2049025,0x9025902490495920,0x495203249020604,0x525249549050d3f2,0x3f24934954950249,0x93289208532d3f1d,0xf06325253d3f2495,0x96246d52324954d3,0x359662f24955d3f5,0x603585209202cc3f,0x1206d3f393581205,0xf051d85310912093,0x80610961d39516d3,0x3f7907d3f7a05086,0x90a97b0a99d3f08d,0xd3f1a050b83f87b7,0xd3fcd3f8bd3f790a,0xed3f790d90d907bd,0xf0e3f0551d8fd3f0,0x70f3e3f052e3f1e3,0x55e3f4e3f770f507,0xe3f8e3f7e3f6e3f0,0xae3f89050ca3f89,0x900e3f392079009,0xf809390397b79079,0xf905ce3fbe3f09a3,0xe3f3961d0790de3f,0x3f00901e3f09390e,0xf3f01f3f0f3f7bfe,0x7907900900979092,0x906e3f23d7b9d3f2,0x7b5f3f04f3f3f3f7,0x3f99fd3f7b66f3f0,0xf26d0908e3f3927e,0x902e3f26d39307f3,0x7950583979079097,0xe3f0923908f3f798,0x3f09f3f7907a5089,0xd97b790a97b0a9af,0x3f0d9bf3f790d950,0xf8df3f7901a508cf,0xa500a07b0ff3fef3,0x7baf3f7907909900,0x50004f79023d7b79,0x9957b990790790ea,0xcf3f7b9907b104f0,0x390790090890879,0x9039204f79397b79,0x95404f304f079097,0x7b504f009790790f,0x909804f0704f604f,0x5908507907900907,0xf10904f7a07a6040,0x86a7a037a8120a04,0x4f811907d3fc83f,0xf03017312017792b,0xd04f1c04f8d3fd83,0xf70f198c04fe04f0,0xf70f04f7a05904f8,0x4f1114f0014f8d04,0x181621f05a04f821,0x9d3fe83f314fc3d4,0x3934414f1191014f,0x97a114f514f0b04f,0xdaa9150a907074a,0xa0da0a90da0a9015,0x614f04040614f10d,0x1a0c980850a9714f,0x490914f401a6056d,0x6031a0b14f20a14f,0x6a81706a540ad3f8,0xf20d14f77920c14f,0x40bd3f8603120e14,0x4f2124f024f0f14f,0x7171cd3f632b80e1,37722748916081]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := az stop_W 219 [0x5d97d73295d51077,0x30b51097d7432104,0x7d74325106997d84,0x103a97d843510699,0x942510797d84325,0xd0787a1f43251078,0xb51045d7432512b,0x5a8435106945d743,0x10745d843210745d,0x432517b00f709425,0x769743258a1f077,0x9a1f432510784351,0x41e843251071be8,0x2510741e8cc43251,0x78430b5106b7094,0x430b5107cc430b51,0x3a8430b51055d7cc,0xb5103a7430b5107,0x5a8ea430b5107843,0x30b51078430b5107,0x5970940b51077094,0x30b51078840b5107,0xd078abd432510784,0x43251069843251a3,0x984325106955d8cc,0x769598094251076,0x43510e0d76984251,0x698435aa1f107698,0x3b07697433be5107,0x8abd435107698451,0x6b6974351a3d0769,0xcc43510769843510,0x6955d7cc43510697,0x4351073a69843510,0x517697435103a697,0x43510197698490d3,0x769843510769898,0xc435107698432c51,0x769843510769fc8a,0x5107695a8ea43510,0x6970943510769843,0x5107695970945107,0x1969743510769884,0x7435106989743510,0x69f0d7432c51069,0xc748c35106974351,0x435106974351069e,0x6974351069fc7ac,0x42a35106974354a1,0x690a743510698a7,0x97435c9106974351,0x51069ba7ea435106,0x69743510695a743,0x943510697434951,0x1069874351069597,0x7743251792d7435,0x3510723d74325f6d,0x73a842510770d74,0xcc4325106b843251,0x6b3a7cc325106b7,0x7094251076b83251,0x16b92d709251076b,0xb743251092d74325,0x6be4e74325f6d06,0x7437be5106b74325,0x6b70d7435106b23d,0x743251070d742510,0x5106b8984325103a,0xb84322c5106b8432,0x25106b8ac4325106,0xb709325106b70943,0x5106b59709425106,0x103a8325106b8742,0xc325101978cc4325,0x1a78cc325107898c,0xcc25107597432510,0x2510770943251078,0x1078432510788094,0xcc32510197cc4325,0x25c91074325101a7,0x6b7cc34925107cc3,0x4325131d77432510,0xbd10774325b0e077,0x774322ad1077432c,0x1d2510774364e510,0xd74325103a55d848,0x10755d7325103a55,0x743251031d70925,0x510855d74381d251,0x73a8432510397832,0x221d107743221d10,0xd743210744d3a843,0x251073a843210744,0xa8425107c73a8094,0x1973a8490d325173,0x3251073a89832510,0x3a5974251073a598,0x432510393a825107,0x1f103a8432510397,0x3221d103a74325ba,0x3a84321044d3a74,0x9425103a70943251,0xc3a74325107c3a80,0x32510193a7425107,0x3a8974325103a898,0x4322c5103a832510,0x3aec848c325103a8,0xc4325103a8432510,0xa0a842a325103a8a,0x25c9103a74325103,0x103a7325103aba73,0x4325103a59834925,0x3a597325103a597,0xd64325173ad74251,0x251197898432513a,0x7743256a0197843,0x12d325107843256a,0x1978412d2510774,0x925101977093251,0x398983251019788,0x43da510789843251,0x510789843da51077,0x7746c325107846c2,0xd2510789846c2510,0x9709325107898481,0x5107889809251078,0xe8432510c00f732,0x2510c0e74325107c,0x774322cc9107843,0x2510764d8420dd51,0x107842510764d743,0x2510703d843286d5,0xa1f7432518be0743,0x74d251077432510c,0x5107842566d10774,0x3253ed107808d432,0x77432107f0d5a84,0xd43251078435153d,0xf7432537d107819,0x5107dbd8432510d0,0x77432510dbd7432,0x1dd2510774383d51,0x71d7432510771d84,0x3251d4e078425107,4614167781492]
theorem stop_l_7_7 : ae true stop_T 7 stop_d_7_7 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 2015 [0x17324f06dd3f860,0xf0c98524f10424f4,0x24f1e04f0570f224,0xf7214f45914f8783,0x505497a78424ff14,0xf04f624f81a024f1,0xf1124fd14f05a14f,0xf19724f0da81a524,0x356d04e14f109b14,0xf824f224f3c14f39,0x1717921a0924f724,0x3f119030a24f1212,0xc9119b24fed3ff8,0x9b24f70d90d9c24f,0x104901e24fd24f0d,0xfd3f093f40314f10,0x90e24fc24f31d24f,0x3581206a5050458d,0x92bc8171d0551d85,0x9293f3917312013,0xbc39340971d39201,0x234f8905134f809,0x9393f434f334f809,0x4f829739009071d3,0x834f734f634f7553,0x9493f390934f7070,0xfb34f4a34f009010,0x9466d09d34f0c34,0x3ff34f66d0090090,0x44f4014014f23d69,0x344f04244f0144f0,0x893f1d24f499793f,0xf405444f4090fa39,0xbce24f114f39593,0x44f0966d434f334f,0x905850644f390395,0x744f39f34f8f903,0x121f920109993f39,0x4f189d93ff903052,0x944f890505aa2084,0x49895151391844f3,0x944f3f90151a44f5,0x495e93f06df98939,0x4f5051da3e3f4945,0xf05f93f8c44f6ab4,0xa3f70e44f581d44,0x54f5051f44f4e3f,0xf1a3f1050c44f890,0x354f254f5154f5e3,0x5554f8834f1454f0,72308259401699344,0x154ff44fd44f39bc,0x654f2f2f762f5151,0x4954931d76d754f,0xf954f810fa0da0da,0x54fb54f05a54f234,0xd54f71d090f971dc,0x86d511e3fb93fbc0,0x51fa064ff54f1549,0x64f8510164f3f2f1,0x654f52a3f176d052,0xf862f0464f5364f1,0x31d86d06a664f564,0x64f754f3a3f5764f,0x964f498549864f1,0x90549b64f6a5a64f,0x4fd64f0960fc64f4,0xa3f45495f64f01e6,0x74f1da0da16e3f5,0x6a3f4274f01174f0,0xf7a3f56a41da7e3f,0x54f3936d374f08e3,0x6d574f5474f454f0,0x614f2e3fc93f16d3,0x774f674f1010724f,0x4f2f962f5c0fc90f,0x85874f05864f564f,0xa74f974f810f9bc,0x515109e3f8a3f4bc,0x74f5150c74f1b74f,0xa051f74fbbe74f1d,0x4f515bb31d084f0d,0xda49849549284f18,0x90484f491384f490,0x910501684f584f04,0xf049549849154984,0x5884f49f5d851784,0x4f49515984f49049,0x21d10108151518a8,0xdab84f0da0daa90,0xc84f08fc10104901,0xda08fce84f1d84f,0x94f094f04901f84f,0x1da5da01da101011,0x51010104901da1da,0xda10394f1549294f,0x5494ffa101081da1,0x74f16dbc5f2fa62f,0x4954931d76d184fd,0x10da0da0f84fb84f,0x94f594f08f40f010,0xf154986d510f9fa6,0x4f6f2f1fa894f794,0x96096d2928501028,0x20554f10134f8908,0xfaa3f86a89038981,0x35b94f81a94f0ae3,0x20161d0930c93035,0xd94f03c94fa94f39,0x93201510080fe94f,0x334f793f94fb94f3,0xa4f0a4f96d089101,0x4f2a4f8434fb50f1,0x92029082054a4f3a,0x6810106a4f5a4f18,0xa4f810107a4f1518,0xf6a4f8510102a155,0x69063035010107a4,0x1691610910f930f9,0x5218909101091092,0x95498a4f485309bb,0x19a4ffa392891094,0x50fba4faa4f01089,0x1ea4f3131b6da6db,0x3031970151303503,0x20b62f31654f3930,0x76d3932309754f39,0x90fa3930f0d39aa,0x30930bc3932056a2,0x392109230c933930,0x405363139031071d,0x7020239c19309391,0x1518960fa4f29019,0xd30f98205010102a,0xf490534f70f96082,0x8603f901b4f20a54,0xfa44f0634f40be3f,0x3f831b802b4f2b54,0x4f10734f70ce3fda,0x309b83b4f103a0c5,0x570de3fea3f84b4f,0x50fa3f836a81206a,0x91b4fc94f089820,0x5b4f030710912b4f,0x2d036b4f3b4fe94f,0x51606930534b4f8,0xe90fa4f252908303,0xa5c9086d0946d202,0xb3f8b4f7b4f07096,0x4f6b4f1a34ffe3f2,0x3f60b3fb94ab4f9b,0x4934f1c90f3fb9ee,0x1b9f54f1d54fb34f,0xb9cb4fc9bb4f5917,0x9db4f7b4fb9c9b94,0x1f3f3b3f0eb4f19c,0xf4a04b3f4901c34f,0x64f10d34f4a02f3,0xeb4f4a6c0f01190,0x3166d793eb4f7b4f,0x1095b3f08b4f3009,0x96b3f039fb4f040,0x64f097b3f3f62f01,0x34f7930db4ff94f1,0xb4f31a4f0c4f031f,0x10932c4f1c4f180a,0x6690c0910910995d,0x1209026ac6d0911c,0xc4fb910913496513,0x4f4c4f141691b961,0x167c4f6c4f95d5c,0x4f011914a4912c4f,0x19410ac4f9c4f18c,0xf313531303109103,0xf5c4f109301304c4,0x13151015109108c4,0x1519710900910109,0x4f6c4f8bc4f09103,0xfcc4f316940935ac,0x39825494ec4f1dc4,0x4091851961061091,0x16104fc4f1019020,0xf0151016101dc4f0,0x4f03030710d4f9a4,0x37c4f2d4fba4f1d,0x59b3f8313ea4f13,0x505fb4f20264f505,0x5201294205023d4f,0x3154d4f323132121,0xf5d4faa2172f3521,0x1b74f364f51616d4,0xa252272f651f5212,0x2372f09c74f3935a,0x393035309464f393,0x541d3b4d009d74f,0xd30309564f3941d3,74815439843904852,0x90bb719d6d091d4d,0x29d4f8d4f51d6d30,0xfab3f52bc4f3bb75,0xbd4f6aad4f171dc3,0x8d4f0936a5251215,0xf2c9023084f09230,0x764f09409ec3fbb3,0x4f892dd4fcd4f093,0x209184f39203099d,0x9864f39325303035,0x284f092303933930,0xa981202a10507a60,0x90d90964fd98d9aa,0xf80d9aa12102d98c,0x9ed4f7690a2c9ed4,0x8c983fd4f8dc4f24,0x5382384f48d92535,0xfd9c98d9aa2358c9,0x71200a2c9fd4fa64,0xf71979380e4f3121,0xa9aaa932ec4f484,0x501a61e4f0120a9,0x584f106081202a1,0x4f1068352e4f0a91,0x3e4f121717935868,0x1e4f031991209930,0x1205aa501992e4f2,0x930920784f393858,0xa105089603109120,0x9aa56a0c90381202,0x4e4f0aa09aac64f0,0x92a16e4f695e4f6,0x15aa23aa09aa0092,0x12158e4f6a7e4f16,0xc93583606036a525,0xf9e4f792984f0920,0xd64f09409aa25ae4,0x40579e64f39aa092,7943057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := az stop_W 211 [0x51078432510da1f7,0x456d251077456d32,0x1f5107425179d077,0x432510fa1f7432ea,0x7a7d7449d251077,0x84ed432510784251,0x2d1078432510718d,0x3251fdd07809425f,0x25e743251fdd074,0x473d325107843251,0xd51077473d251077,0x8ccd4325107842f5,0x7c1d8432a5d5107,0x5107c1d598094251,0x2d85ed4325107842,0x324a107843251077,0xf7094254a1078ea4,0xa2510784325100b1,0x8432511b1f070942,0x251078e8d4325107,0x4321075a8a8487d3,0x51078094251078a8,0x78cb3251077cb432,0x27a510774327a510,0x5107094251070a83,0x25103b1f74322b1f,0x51d7484d25107743,0xa432c91078425107,0x107709425c91078e,0x325104b1f70925c9,0xed743251070ed84,0x3251011d78432510,0x725d84325111d774,0x432510dbe7432510,0x5aba84325105b1f7,0x925107ba7432107,0xbbd0743251bbd078,0x4325106b1f743251,0x510784325107d0d8,0x440d251077440d32,0x1075a8425d4d1077,0x4251075a59809425,0x7f4d8aad43251078,0x942ab51078432510,0x107827d432510780,0x425107aa84a2d325,0x78425107aa59809,0x74e251074374e251,0x784325107b1f743,0x3d251077493d3251,0x107842510765d749,0xca51075980942ca5,0x4e743251084e7842,0x2510e00f74325108,0x774e1d325107843,0x46d2510774e1d251,0x2510784251075974,0x8094925107709449,0x25109c843251079c,0x784325109c70943,0x3d9510770943d951,0x5970943510730d84,0x9425107880925107,0x79c7094251079c80,0x809425109c742510,0x707d80942528d107,0x42d9510780942510,0x30d7094d95107709,0x4323c10770945107,0x1078598432fa1077,0x597425107c597425,0x131d75974251ecd7,0x597423c107597425,0x8d510759842fa107,0x7843251e9d08842d,0x51e9d0743251e9d0,0x77432e910788432,0x432f910788432e91,0x108b1f7432f91077,0x7490d32515b74325,0x1f107490d325150d,0xb90d32510743259b,0x107490d327a5108c,0x325100a890d327a5,0x7434924ad107451e,0xd10597094324ad10,0x74324ad10874324a,0x10fbd74349210fbd,0x43210fbd59709432,0xab1f743210fbd87,0x4bb1f32510743251,0x5107490dd3d25107,0x1f325107490d96d2,0xe74325db1f1074cb,0xd32511a7432510d0,0x7490d3d95107490,0xd3251070951e3251,0x7490d323c107412,0xf325107490d32fa1,0x7490d32513974eb1,0x2f9107490d32e910,0x8746c325107490d3,0x108f00f751e32510,0x74351fb1f0797325,0x50d797432519cd79,0x3250c1f079743251,0x8432110f10010f74,0x5b797432ece51079,0x310f10210f743251,0x9843251e0d797432,0x5139797432510397,0x974325d6d0797432,0x6d1079743217d107,0x7412d25107974327,0x60d769d3251060d,0x5103960d815d3251,0xd7432513960d7432,0xd060d74325d6d060,0x217d1060d743250c,0xd743276d1060d743,0x1060d7412d251060,0x4251060d59709425,0x1f797432ebe10797,0x9d2510797432101c,0x8769d32510197096,0x5101a79869d32510,0x797432511a797432,0xc25107974334e510,0x9715d3251077d746,0x5101970915d25107,0x15d3251089715d32,0x5974a0d15d25107,0x15d325107415d251,0x8709415d2510709,0x2513ad79715d3251,0x9743256a01979843,0x1070d79743256a07,0x7093251019798425,0x1987980925101979,0x743da51079732510,0x79897481d251079,0x74325101fd709251,288345945360]
theorem stop_l_7_8 : ae true stop_T 7 stop_d_7_8 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1642 [0x3927902a1050f960,0x93f64f39aa23a84f,0x7454a93579860357,0x102a107064541a60,0x92812a103501a3a9,0xbe4f011903120147,0xf15ce4f30199fc3f,0x6ad9c9d96ad9cb3,0x7a6ee4fde4f0121,0x92ad92e6d81206a5,0xb6ad914d96db3f2a,0xa35871060603d923,0x7171700a6312121e,0x6dde4f1f4f00f4f1,0x3f4f52f4f1f4f3e,0x3120147920ee4f5,0x201419f3f5903013,0x4f4f4f412141af3f,0xd9120d90d97a05f,0xa90a906f4fb84fc9,0x1792ba0120a90a90,0xf3f230a24f121217,0xf7f4f0c91212129b,0x4f314cf3f20ba5f4,0xc84f7792d904c97f,0x3f86030920fc4f20,0xd84f30d0460f40df,0xef3f632b088f4f20,0x6f6d030c91717171,0x7d4017e906ff3f8,0x70ff6d0c98e84f10,0xaf4ff84ff6d56d36,0x69050607070701a0,0x94f10786702a757,0x4f10305850350210,0x1717920bf4f81019,0xdf4fbf4fcf4f1212,0x59ff4f00a3ef4f13,0x205f105f3005f030,0x90230102a1515060,0x44fc913f3feb3fc,0x1c91021c9525c901,0x5aa1db61793231c9,0x3ffb3f4c93c9b0d3,0x74f144fc9414f4f,0xc9b0d405faa305f3,0xdbcf4fc94f4f7923,0x520141004f2c923,0x505f079012015069,0x2a105050603180f,0xdf4f030280f80106,0x130301779201505f,0x174f244f5f3f0c3f,0x511925c9194c90c9,0x50c95060d0d19c91,0x60380f1981902a10,0x4f99196996605f04,0xba394f4104f2c929,0x70f344f6f3f1c3f4,0x51f21ba705f274f3,0x660f40603505c99,0x392ef4f990c93581,0xd3f3913036a1201,0x352121f920940109,0xf805f35212521892,0x6a392c3f78939805,0x93a757f960295739,0xf26a392092a39202,0xa3913b6a391393c3,0x3f39f910350f9396,0x96a09140096a094c,0x6a5089603096a098,0x5c3f232a09238120,0x80936a0914091d3f,0xf9896a5836a02d3f,0x5f89212177930353,0x96da05f8f60f4090,0xc92d05fc05fb05f0,0x374f096c3f2396a0,0x5f2034fa194a83f0,0x5f00903a05f09e0,0x92a1115f69015f6f,0x4f6f4f0920900930,0xf2a6dfa4793030af,0x7c3f3923b05f5e05,0x1204f397f3f3d3f2,0x12136ad20f444f14,0x36a3923af2f772f2,0x209b6d7926a4494f,0x317d82d0093c05f,0x9214792037d27d3,0x2039474f615f515f,0xf2a4f774f544f793,0x915f815f79009715,0xc3f09a83f009a15f,0x74f924f714f9c3f8,0x15fb15f300930306,0x3092a4fe15fd15fc,0xf03025f0f15fff4f,0xf7932395125f3f15,0xf715f3a4f474f644,0x932339574f339105,0x25f205f3094a4f7,0x60f40304f860125f,0x80d4f20594f40d00,0xd70404f4d3f831b0,0xd4f103a0694f1013,0x1905f017d309b082,0x47d083177920225f,0x2d3f98303031557d,0x57d83031b047d88,0x5f525ff93017d39b,0x2390974f39321062,0x7d525f0392391403,0xfb9725f214504f22,0xc9604fb98f3f6ac3,0x4f1a74f92d4744f1,0x4fc9bb4f2121b979,0x5f27db9c9b92b9cb,0x704f237dc9625f22,0x804f4a05d3f2014,0xd4a02120894f10cb,0x9659028247a59037,0x5904214582695902,0x487170126129608a,0x1821212470160e90,0x325925f439825f32,0x25f10920296973d0,0x343289024091469a,0x2f9645d025b25f4,0x2090142096c25f42,0xb4323020a700a00a,0x296903692959021d,0x8290821949929503,0x5f4323825f433920,0xd083432543b25f92,0x82945d0690829673,0xe25f4d25f2960690,0x35f4b92b9209f25f,0x92135f4695902460,0x4091542029646940,0x5252502050094812,0x6906202905969298,0x7202235f06029029,0x35f4029045964020,0x6d402506d454022,0x4335f242094f4d02,0x72f2959aa209435f,0x4e4d2959c929234d,0x52329029590292b9,0x52020535f202932,0x3835f735f09635f,0xf1414935f2094141,0xa35f46152935f635,0x35fb35f462092591,0x91b35f26735f241c,0x35fa35f835f24146,0x523231523241461c,0x202908313d35f243,0x302902920e35f290,0x2e90205303e35f0,0xf35f25939405d392,0x234082f29596a239,0x2029092092540929,0x510124020290535f,0x2902352188921890,0x29590520d35f293,0x5252559523513132,0xd303541d03530252,0x7252030393033941,0x2032892829525291,0x4d962d9239339325,611986834]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := az stop_W 184 [0x4d797420dd510797,0x325103c1f7425106,0x7974325104c1f74,0x566d10797474d251,0xf7435153d079742,0x1f32510743251041,0x974383d51079745c,0x71d79741dd25107,0x74325106c1f74251,0x5107974325107c1f,0x425179d0797456d2,0x9c1f743258c1f107,0x49d2510797432510,0xc1f742510a7d7974,0x2510510f7432510a,0x797473d251079743,0x5d51079842f5d510,0x2510c1d79598432a,0x10798cb325107974,0x327a5107974327a5,0xcc1f7432bc1f5107,0x84d2510797432510,0x7984251051d7974,0x5c91079709425c91,0x7432510dc1f7092,80353980166648401,0x432510fc1f743251,0x79ba74325100d1f7,0x325101d1f7092510,0xd7984325102d1f74,0xd2510797432510d0,0x98425d4d10797440,0xf25107425105a795,0x4325104d1f7433d1,0x5d797493d2510797,0x325105d1f7425106,0x797432510610f74,0x6d25107974e1d251,0x7970949251079744,0x25107959743d9510,0x797094a0d2510709,0x511ad7970942511a,0x7094d95107970942,0x1079709451030d79,0x7432fa107974323c,0xd0e79742510d0e59,0x423c107959742510,0x1079742fa1079597,0x7432f910797432e9,0x1cd107434921cd10,0x4321cd1059709432,0x102cd74321cd1087,0x9432102cd743492,0x2cd87432102cd597,0x94d325c910743210,0x2510794d325105a7,0x94d325108794d349,0x2510794d3254a107,0x4d325108a794d2a3,0xf10794d325100a79,0x107d1f794d3256d1,0xd38d1f510694d325,0x894d381d2510794,0xd00a842a3251b0d,0x25c91b0d0743251b,0xba7ea3251b0d073,0x51b0d05a73251b0d,0xd07349251b0d0732,0x1b0d0597093251b0,0x1f73251b0d087325,0x1b0d073251b0d09d,0xb0d0bd1f732ad1f5,0x251b0d0cd1f73251,0x70d73251b0d06b73,0x4a1b0d073251b0d0,0xa72a3251b0d07325,0xb0d00a73251b0d08,0x843251bc04d73251,0x10bc8432510bc72d,0xa2510bc88ea4324a,0xa8487d32510bc842,0x80dbc743210bc5a8,0x8cb32510bc743251,0x510bc74327a510bc,0x742510bc0a88327a,0xed1f07432dd1f510,0x4325111dbc743251,0xd1f7432510bc25d8,0x3d2510bc7432510f,0x1f7496d2510bc74d,0x32510bc84325100e,0x743251bc92d7440d,0x131dbc743d9510bc,0xc74323c10bc74325,0x25109c88432fa10b,0xbc7432e910bc8843,0x2f910bc88432e910,0x197432f910bc743,0x6c3251019843da51,0x8974381d25101984,0x51019889843256a0,0x89743256a1989732,0x511988974325199b,0x106b832510889732,0x3565e1019743256a,0xe84325710f101984,0x1019884325101955,0x43256a0b4d73256a,0x3cd743256a06ad7,0x256a0810f743256a,0x6a0743256a06b743,0x256a060d7412d325,0x19743256a070d743,0x191e1f875d43256a,0x6a65e019743256a0,0x84356a01945e7435,0x5e843256a710f019,0x2d019743256a0195,0xa3256a01983256a3,0x9743256a0190a842,0x6a01987093256a01,0xa0743256a0197325,0x254a6a074325f2d6,0x6a0743256a08a743,0x43256a0ba74325c9,0x6a0aa7432ab56a07,0xb7432ca56a074325,1126525454]
theorem stop_l_7_9 : ae true stop_T 7 stop_d_7_9 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1320 [0xd9292059c9262908,0x202a959021a01a2,0x5020521a18290254,0x8209296946262092,0x9282952529595290,0xf908092025909268,0x9047952792794792,0x40254024a974847,0xd924d92040248251,0xa7482d92d9254d92,0x24820045f4041727,0x60e9084020717298,0x7069084040484171,0x8104025402959070,0x40400a2145f1284,0x2481414615262c94,0x90290290843521c9,0x4608302029029695,0x64192959c9405919,0x51f254c940206190,0x8145f2984045904b,0x543923923a439297,0x2908251029392392,0x93a409209240920,0x6a24020289298092,0x7d029234182f2959,0x2445f432577d4326,0x23254377d2324343,0x829824824445f339,0x45f0367d29020290,0x83040545f8892835,0x4d2959c92367d290,0x40295902959b94e,0x5645f4303408908,0x4093030745f76343,74467947015658822,0x13039845f3131931,0xd3d1030f969945f0,0x70a1010914130969,0x872990279901970,0xb45f02a45f720929,0x1907a5082070929,0x7820290d9290a919,0x197070a708e973a0,0x7219757299027990,0xeb0204029082529,0xa01510eb04131313,0x1013131eb1313010,0xeb10c45f17931990,0x31815187d01eb31,0x139e45f31eb30301,0x109015055ff45f03,0x3101093a7d97d153,0x31eb131303010179,0xb10c45f179319901,0x9187d010131eb31e,0x3010455f151355f8,0x1810315655f555f0,0x8310a90a90130eb0,94732345741082881,79099444447969515,0x755f412121411914,0x21ca02106f4f855f,0x6012119c9855f121,0xf33a02b8a0630ba8,0x680ba17171630955,0x140e910a55f70e90,0x700a731af4f0ba8,0x9363ba1532153075,0xa755f23c60f33a3c,94832955668744507,0x3033a04693030ea3,0xa99199983a369070,0xc919419ba990519b,0x645f4387d28c45f2,0x5f33a36a3b845f13,0x1bb55f0683a02e4,0x69c55f030f45f33a,0xfd55f0055f33a09b,0x14d55f0241403e55,0x9d3d1b96b9f55f12,0x7d1b9a45f2b91c9b,0xfba2b9065fbab929,0xa6955d04a1214e55,0x304aa7d10b45f204,0x92135313215165f,0x5d32892135a15203,0x52165f5251631521,0x1d13092510902532,0x5212135352532350,0x4909209295212121,0x7935313215638918,0x5f30093132892135,0x1098179092515a26,0x65f2465f365f4909,0x765f1665f4985d15,0x513965f13865f213,0xb65f213495a65f21,0x15d65fc65f121535,0x89f65fff2f13e65f,0x175f25215931075f,0x12475f16375f275f,0x935315575f136359,0x9151775f32675f3f,0x875f315313215139,0xf65f364953515135,0x1523138521975f32,0x5f30951b75fa75f5,0x665fa95135321587,0xf6813131c75f3216,0x1535075f765f3965,0x5f109123d75f1515,0x353215975f003f67,0x5915951e75f24951,0x91249f75f5259161,0x85f59161365f515,0x1549521232135912,0x25285f185f249512,0x13213151385f2495]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := az stop_W 227 [0x256a074349256a07,0x8743256a05970943,0x2511939d743256a0,0x9b743250b4d9b743,0x509b8ed7432f0e50,0xb7432506ad9b7432,0xd32509b7432506b9,0xb7432509b60d7412,0x50199b84325070d9,0x3250199b0a842a32,0x9b87093250199b74,0x43254a09b7325019,0x9b8a742a32509b7,0xb7432509b0a74325,0x432509b74325c909,0xb5a7432509bba7ea,0x43492509b7432509,0x9b59709432509b7,0x1d8432509b874325,0x119a1d743251019a,0x43252e1f01974325,0x35e842ce32510198,0xe10b4d743251019,0x12d32510b4d8432f,0xd842a321019b4d84,0x9d0d8093251019b4,0x25119d0d74325101,0x9843253e1f019743,0x51019843ce325101,0x106ad8ed74324e1f,0x43251070d8ed8432,0x1980932510198ed8,0xfbe019844ce32510,0x210196ad0a843251,0x197432511937e743,0x251019843255e1f0,0x2510190ce846e1f3,0x8412d325103cd843,0x3cd84325103cd70d,0x2510198093251019,0x2511ce019847e1f3,0xd74325101992d843,0xf6d0197432511992,0x8435101923d74325,0x106b7412d325106b,0x32510196b8412d25,0x988092510196b709,0x510198712d325101,0x8093251019712d2,0x925107412d325c91,0x8412d251087412d4,0x1193974325101939,0x74325d6d01974325,0xd1019743217d1019,0x251070d60d843276,0xd84251070d60d743,0x960d709325101960,0x25ad101970925101,0xd8843210191ed743,0x1970d87325101970,0x4325ad1070d72510,0x70d8432101ed70d7,0x51070d74325105ce,0x3251070dc1d80932,0xaa843251070d5a84,0x51070d843251070d,0x449251070d7432ca,0x70d8743251070d88,0x74251070d8732510,0x51e0e64325119e0e,0xe74325108e1f7432,0xc4a1019843251075,0x4320dd5101984322,0x1974325101964d8,0x5101903d73286d51,0xe07322c510198832,0x25109e1f7432516c,0x98474d3251019843,0x510197432566d101,0x3253ed1019708d32,0x1f74321019f0d0a8,0x510be1f7432510ae,0x978c325101988432,0x198ad79ad325101,0x743251ce1f073251,0x3d0197432510de1f,0x19d3251019743515,0x9ec8832537d10197,0x383d510197325101,0x198ac3251019884,0x101971d8431dd251,0x7432ee1f51074325,0x510198432510fe1f,0x251019a7d8449d32,0x8d74ed3251019743,0xf2d1019832510191,0x432510f1f0709325,0x51019843251085e7,0x2f5d510198473d32,0x197ccd3251019743,0x1019c1d832a5d510,0x4321f1f510709325,0x904d84325102f1f7,0xd325101974325101,0x198325101972d75e,0x4a1019842a324a10,0x4325103f1f709325,0x195b84325104f1f7,0x43251195b7432510,0x19842a32c910198,0x25101988092a3251,0xe7432519ce072a3,0x5101950d84325103,0x843210190a8a8432,0xace070932510198a,0x843251001e743251,0x101974325101980d,0x8327a510197cb325,0x190a843210190aba,0x510190a880932510,0xd8484d3251019832,0x9101984325101951,0x325105f1f709325c,0x198432516f1f074,0xd25101984d3d3251,0x440d325101984396,0x95a84325d4d10198,0xf1f2510709325101,0x974325108f1f7437,0x19f4d7aad325101,0x932ab5101983251,0xa5e7432519f1f07,0x27d3251019743251,0x19aa8a2d32510197,0xd325101980932510,0x84325101965d8493,0x101980932ca51019,0x6d25101984e1d325,0x198325101987434,0x9251019709349251,0x19743251047e7094,0x32510198843d9510,0x47e7092510198709,0x3251047e73251019,0x80932528d1019809,0x19809325101907d,0xd95101970932d951,0x70935101930d7093,0xc1019743251af1f0,0x98432fa101974323,0xe910197325101985,0x987432f910197432,0x101939883251e5d1,0x9883251193987325,0x910198732567d101,0x1f732f910198732e,0x1f325107432510bf,0x74df1f3251074cf,0xf1f510775d327a51,0x432510ff1f7432e]
theorem stop_l_7_10 : ae true stop_T 7 stop_d_7_10 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1805 [0xf2159321212103f1,0x5585f12632525485,0x6275f175f252f931,0x53521215912685f1,0x785f10a10a610a13,0xb13985f1885f0a18,0x1991465f99131318,0x85f1318b9918a85f,0x1375f813c85f138b,0x98b3131813d85f15,0x5f1091d65f091313,0x95f8b30913f85fe8,0x2183f9315195f130,0x31295f31318b885f,0x8985f3c85f8b6131,0x1091093151091393,0x81a9181818098109,0xa91d9131a9395f8b,0x95f38158b8181d91,0x695f8b818595f184,0x95f395f18795f10a,0x38995f131318b138,0x18a95f19913695f1,0x895f318131818b99,0x313839b95f318b31,0x8315d95f13c95f8b,0x913f95fe95f1091,0x170a713365f0a181,0x1313215363171713,0xf1313131021785f2,0x1a5f13100a5f8565,0x12a5f79213130a5f,0x85f665f14d3a5f70,0x5f5a5f79374a5f38,0x13996990a1985f76,0x1915a1913119995a,0xa85f213132153631,0xf131040486031021,0x1482a5f3430131a5,0x40b85f2990393190,0x865f430316a5f320,0x5f965f713a5f3138,0x21353215175175c8,0x65f3903910212a39,0x8317a5f4f939218a,0x913203092f93937,0x202389151538b65f,0xd298128930a5d138,0x91bb1313215363b7,0x9a5f1d85f81e65f4,0x921aa5f810303f10,0x5f31201ba5f9a5f3,0xa5faa5f3932131ca,0x1b7d3189018075fd,0x10313103131ea5f3,0xd35f293017213930,0xf09155a121431523,0x5f109309c5d13175,0x21275f21090b5ffa,0x215363b2d1a2d091,0x21e85fb916121313,0x4b5fb91b95a13b5f,0x1f85f4a1475f2121,0xf15b5f4a10b5d102,0xf3131403b5f83ba5,0x5f393a2d03131ca5,0xb2d31090315b5f4b,0x5f5a095f36313531,0x1b36b5f5a340347a,0x1195f575f317b5f3,0x17b5f0da5f131313,0x9031ea5f3138675f,0x30555f308b5f406,0x510655f38a319b36,0x3035308a01018b5f,79117194721598303,0x1350517175148914,0x5f310140bb5f9a4f,0xe903db5fba4f0cb,0x3215775f31ea4f31,0x3297215eb5f23517,94915610260148390,0x20c5f35afb5f1302,0x822c5f1c5ffb5f48,0xa34fbd9231513132,0x3633c5f531353215,0xc5f155a2c5f32494,0x132151530c5f1e94,0x40a9232199635c5f,0x3202821316c5f321,0x3063137c5f131631,0x53687c5f25c5f135,0xf930f96936358381,0x1405386353536138,0x6132153633930939,0x1390363135313215,0x1563109391353063,0x9209109851353132,0x15a265f500931328,0x4149961991430925,0x75f1313131021a92,0x5f5101513531318e,0xea9c5f399101718c,0xd0a10210a6171321,0x5f321ab5f2d921c7,0x3cc5f130404861bc,0xa41616171353216,0xfbc5fc7d31dc5f51,0x161191435ec5fcc5,0x8590303159146915,0x3151015135303104,0x5f1c5f8d2f101191,0x5f1d5f0d5f0482fc,72427444311515132,0x1353230303015063,0x5f25a05ac0d60a96,0x25d5f5ac0d4d5f3d,0xa5f295f6c75f6d5f,0xf5a0d5fa9211d5a4,0x5f29d5f8d5fa97d5,0xf0ad5f7d5f705a39,0x693099d5f0a938d5,0x15161213bd5f1321,0x75f0303d7d20d102,0xbd5f1d5f1c90d9f,0x1515a3d90d7d3821,0x1617dd5f32b36320,0x5a815a05a10215a5,0x3635a0686013c2d1,0x353203430d5a495f,0xae915a595f816171,0x5a1515a105a10415,0x3695f216bad5f131,0x1dd5f2d5f1a01c2d,0x1313031021795f20,0x30895f591078085f,0x2153130301ea0a71,0xf32040995f216b13,0x95f23132821316a5,0x913104048631021a,0x4140961092943991,0x1091351010931313,0xa18961213f913090,0x185f31e7d8910892,0x15121285f2125321,0x3925e7d389189189,0x8385f3903913212a,0x289213203092f971,0x91013a1510109313,0x13130e5f89202820,0x3030f96906313b7d,0x3131321b95f485f,0x9103108df7da2d3,0x8a03f93131b2d31,0x3954e5f3e5f19303,0x319339139a6d3193,0x403094e5f3e5fb6d,0x40d5ac95f3631391,0xf31b36b5f5a32034,0x31321d95f585f5e5,0x16128205e5f0e5f1,0x95a1bb5f21e95fb9,0x1685f212f7d1b91b,0xa10b5d1021f95f4a,0x2030912310908d14,0x9109b03f109d5d1,0x37e5f6e5fb2da2d1,0x7d1b91b997d10915,0xa10a7dd5ddb5f12f,0xa088e5f101208d14,0x50d927a920281947,0x721a8760e907829,42911139498614]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := az stop_W 182 [0x105a84325002f107,0x9257e10743910f25,0x7e743257e1087434,0x21067e8743492106,0x910743251077e743,0xd432f910775d432e,0x10743102f2510775,0x9ed510743da5a10f,0x43da9ed51074338d,0x8984381d29ed5108,0x55cd107329ed5108,0x43da55cd1074338d,0x889846c3255cd108,0x338d51073255cd10,0x74381d38d510746c,0xda5107338d510889,0x74381dda510746c3,0xa2c51073da510889,0x743da510f0d743d,0xda510ec748c3da51,0xa10743da510fc743,0x42a3da510743da54,0x5100a743da5108a7,0xa743da5c910743da,0x49da510743da5105,0x1089743da5108743,0x3210f9d897432ebd,0x510746c325103984,0x46c2510ec748c6c2,0x5100a742a6c25107,0x746c32ebd10746c2,0x5c910846c3210f9d,0x48c81d2510746c32,0xc1d8481d2510ec7,0x81d251074381d251,0xa8481d25100a742a,0x2510874381d25105,0x709381d25107381d,0x510897432202f510,0x432510302f73286d,0x251073253ed10897,0xad325108974402f3,0x897432510502f79,0x537d10897435153d,0x8974325602f10732,0x2d1088983251018d,0x98432510bce7325f,0x510897432f5d5108,0x2510c1d889832a5d,0xd8984325702f1073,0x1072d89743251004,0x73254a108898325,0x105b8984802f3251,0x984325106ae74325,0x10a3e743251050d8,0x43251080d8984325,0xa8898327a510897,0x325c910889832510,0xf5107325105a8898,0x2510f4d897432902,0x897432510a02f73,0x32e910897a2d3251,0x7e897432f9108974,0x3251077e87325107,0x889832510398898,0x32e910889732e951,0x8897325f9108898,0x434926cd10732f91,0x10597094326cd107,0x4326cd10874326cd,0x7cd743492107cd7,0x32107cd597094321,0x4a107432107cd874,0x2aa0d251074a0d25,0xa74a0d25108a74,0xd49251074a0d251,0x874a0d25105974a,0x25b02f1074a0d251,0xc02fa0d251074a0d,0xf74a0d2510d02f74,0xc91074a0d2510e02,0xa4a0d251074a0d25,0x5a74a0d2510ba7e,0xd251060d74a0d251,0xc7094325107c84a0,0xa25107c74254a107,0xc0a7425107c8a742,0xa4325107c8425107,0x7c74325107c5a8e,0x9425107c7449251,0x107c874325107c88,0x7425107cf02f7425,0x112f742012f5107c,0x107c212f7425107c,0x7c7425107c6b7425,0xa425107c7425c910,0x7c5a7425107cba7e,0x432312f510742510,0xb61d7432510412f7,0x32510512f7432515,0x61d7432510612f74,0x7a51061d7cb32510,0xd74325161da1d732,0x1061d843251d0d61,0x5161d92d7440d325,0xd743d951061d7432,0xa1061d74323c1061,0x7432513961d7432f,0x1061d7432e91061d,0x4712f325107432f9,0x2510743251812f07,0x32510a12f743912f,0x2f074b12f3251074,0xd9513dd0743251c1,0x43251034dc00f843,0xd1fd84d12f325107,0x510e12f743251034,0xd7432510f12f7432,0x91034d74324a1034,0x4349251034d8432c,0x4d743251034d88,0x322c1072d74322c1,0x3d74324a1064d74,0x22c10a1d74324a10,0x4322c1051d743]
theorem stop_l_7_11 : ae true stop_T 7 stop_d_7_11 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1303 [0x8219202720799199,0x2109296904d10921,0x9014209665d42890,0x4d7b92b920290820,0x965d06904a202960,0x7329624269202092,0x1971974749952492,0x202721972927537,0x9e5f19721970a072,0x7072071717249717,0x5fae5f40919e5f20,0x23a25297219892be,0x82f092959e5f2909,0x723d6d28d4fc03fb,0x82fde5f297ce5f21,0x72129d4f521d03fc,0x3fd82f2952912529,0x1373aee5f27495e0,0xfe5f493249252132,0x90f5f5132495322a,0x5f7f51f1217ad2f4,0x2492f5f52721251f,0x7523f5f5729bd2f1,0x272061f4f5f73a71,0x5195171724971717,0x2f03f12171921192,0x5f5f5f12d6d52125,0x91921212013f126f,0x7f5f19ce5fae5f2,0xfbe5f2925a729192,0x25d272b98f5f7de5,0xf5faf5f23099f5f4,0x161f59359355909b,0x3a59df5f7692cf5f,0xd4f425d769261f59,0xef5f4296590af5fc,0x292b9bf5fdd4f469,0x350382890707207,0x708769082020502,0xfa4f29083a272192,0x932732ee5f73270a,0x4203293193732151,0x22a1209143892329,0xbb32062ff5fbb323,0xa717454992732032,0xa7027570a7992502,0x106f72a404006f70,0x6f006f20a42a70a,0x2419469591904192,0x819119030f5f4010,0x720702cd2f192719,0x20cf5f1f5fa905a2,0x1929192102306f75,0xf5fd90c91029dd2f,0x7027675251071902,0x406f728207361f6,0x30df5f3f5f1a601,0xf707d767e9786717,0x2975207461f044f5,0x91907142190406f,0x8909782a2912954,0x2a12489289298914,0xf5f2992d72129892,0xb1921272b978f5f5,0x9207f5f196f5f29c,0x62d3102028920291,0x212d2d1506f2972d,0xd072d706fd2d29b9,0x6f62dd2d294a21d2,0x305906f431401880,0x46109103075d7631,0x101089014091a06f,85631822862561683,0x9c06f1030f96924d,0x4148101091413096,0x54d92a92959d06f0,0x8f06f1018d248401,0x9116f016f0321204,0xf316f428d0920202,0x6f04148140915416,0x2484014d9290a9d0,74877313467089293,0x4992021321430101,0x5616f228d0924991,0x1024091816f716f4,0xa9018050105916f,0x81a101830130a9cc,0xcc8010a16f30150,0x6f0119130cc12041,0x8d810501cc1401b1,0x16f31cc303130313,0xf1093030e16f339d,0x901801809026ff16,0xf301508130a9cc0a,0x830cc80126f10a16,0xf1515226f38d8101,0x13130cc10a010326,0x1cc1990426f10130,0xa90a9105147a199,0xad06f0a96b26b012,0x8101501d96b0205,0x8a06306b0810601a,0xe90683a16f18d02b,0x16910181f06f016b,0x6f219416b316b703,0x13238d01526f20b1,0x16f377d2b06f906f,0x16f01b24d06d16f9,0x975d03626f0347d0,0xd2121357d116f016,0x6f16b9109726f128,0xf16fe16f1316f282,0x6f0169926f04a1b9,0x1609218101026f41,0x4129691609218602,0x1592179150679479,0x943c930a26f7a359,0x343d90285aa294a,0x20991b26f33a01a,0x6fc26f824d9848d3,0x68e26f73273693d2,0x36f328ca320f26f3,0x48f26f4213100d60,0xd236f136fc26f598,0x81c5fd26f5d0f258,0xd0f258d4436f2826,0x291962c5f136f196,0x6f37e26f38779769,0x2867268d78636f53,39]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := az stop_W 180 [0xc9107432c91064d7,0x322cc9108709322c,0xf5107432510022f7,0x32510222f7432122,0x4d8432ca0dd51084,0x1063d743251063d6,0x7432510322f74325,0x522f74422f32510,0x4622f32510743251,0xd5107432510722f7,0x286d510eb732ca86,0x1087093286d51073,0x432510b5e73286d5,0xf2510745dd325107,0x32ca51003d743822,0x922f732510803d7,0x432a22f510743251,0xf5107432510b22f7,0x432510e9e7432c22,0xc5107432d22f5107,0x432e22f510743d92,0xd51074322c510398,0x4f22f3251074326d,0xf5107432510032f7,0x32510232f7432132,0x5107b10f32510874,0x2510432f743332f2,0x2f74532f32510743,0x287e510743251063,0x1073287e51087093,0x832f51074732f325,0xf743d95104dd7432,0x10a32f7432510932,0x74b32f3251074325,0xd32f7432510c32f,0x4321029d0a743251,0x29d884321029d5a7,0x43251040e7432510,0x105a7474d32100a7,0x74d2ab5107474d32,0x5107474d2510aa74,0x74d251087474d492,0x32f74e32f3251074,0x2510042f7432510f,0x2f74325142f10743,0xb566d10743251024,0x842566d10aa742a,0x66d107432ca566d1,0x742566d108744925,0x32100a7432510f4e,0x743342f2510708d4,0x542f7432510442f,0x4642f32510743251,0xdf0d7432510742f7,0x27a10f0d74321080,0xd0a8327a10f0d643,0xd0df0d7432ca10f0,0x32d4d10f0d743210,0x42f743842f251074,0xa42f251074325109,0x107432510b42f743,0x5d42f1074c42f325,0xf743d9510f0d7432,0x10f42f7432510e42,0x43251039f0d84325,0x108a747ad254a107,0xad325c910847ad25,0x8747ad492510747,0x52f32510747ad251,0x5d7432510152f740,0x510252f748c32500,0x52f43251005d8432,0x743251c10f005d83,0x1005d743251c10f0,0x4251005d8a74254a,0xd5a8ea43251005d8,0x251005d743251005,0x80943251005d8449,0x5d8743251005d8,0x797e325c91074251,0xf2510797e3492510,0x432510552f743452,0x25107ac4325016d7,0x3251752f074652f3,0xa842a3251016d84,0x91016d743251016d,0x73251016dba7325c,0x16d597349251016d,0x32541d08ad732510,0x107432541d071d74,0x510952f7432852f5,0x42a32c9141d08432,0x2f10743251a52f07,0xb325141d074325b5,0xaba8327a5141d07c,0x52f5107432141d00,0x84d325141d08432c,0xf709325c9141d084,0x510de07432510d52,0x4d3d325141d08432,0x41d084325e52f107,0x2f325107440d3251,0xf074325101de74f5,0x3c141d0743251062,0x7432fa141d07432,0x9141d0743251162f,0x8432f9141d07432e,0xa6d7432510a6d51d,0x2f910a6d7432fa10,0x107a7e325c910743,0xc9108cd7a7e34925,0xd7325108cdba7325,0x8cd59734925108c,0xf743250262f63251,0x5152d07432510362,0x4327a5152d08cb32,0xf5107327a5152d07,0x32510562f7432462,0x2d0743251662f074,0x25152d074d3d2515,0x74325762f107496d,0x152d07432510862f,0x4323c152d0743d95,0x2f107432fa152d07,0x32e9152d07432596,4]
theorem stop_l_7_12 : ae true stop_T 7 stop_d_7_12 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1147 [0x36ffb0268d7836f2,0x26272734272fd4f5,0x72e92f26f636fe90,0x6959936f52182482,0x908c920717021414,0x3d98d90661f2c98d,0x82761fc9d90aa121,0x9152a36f52c9836f,0x3212021ca1214146,0xa106276903432327,0x6f74353210a17510,0x21214146c36f59b3,0x5a436f320ea5a353,0x3861f7d0f59d36f3,0x9469423c5f02e36f,0x36f294ea29629082,0xf8d0f5946f36f59d,0x247a29d9124d9961,0x6f5270a29ea297ea,0x2caa61f029125204,0x9733ab36f2759343,0x46f036f469527276,0xd0ff36fc36f59491,0x424c5f0036fc61f9,0x6916109218242469,0x914691094018414,0x925290200924659,0x9079479092969464,0x4559574790f97076,0x7794794392498109,0x4694094791f96978,0x301507a295030902,0x6f346f8246f03015,0x6f020546f3636244,0x120a90a960140664,0x6f6c5f0a9ed2f0a9,0x946f428846f20574,0xa929746f2e4f278d,0x29a9154691a9290,0x21416459b46f2902,0x5162c46f521202e9,0xf521820559021414,0x1a0215912162d46,0x681517121a1591a1,0x3121591692e46f12,0x46f13e4f32151536,0xf88d156f72056f6f,0x356f52182f46f7c5,0x4321519212141462,0x56f8246f0315063,0x6f288d1346f20106,0x6f621282456f1615,0x656f01846f556f44,0x9710202160c70f01,0x590106946f546f31,0x11a290a91028278d,0x3213294971715912,0x1319251193215020,0x46f5232150632132,0xf756f12159121626,0x48156e46fb46f646,0x98427214154d9241,0x1409154856f59092,0x914691615209218,0x2701061582945604,0x152a010921052a10,0x1014901490602109,0x956f0119152a1214,0x1052a12418105014,0x9391242420a56f39,0x10a1091094b56f10,0x6916109218298417,0x2543929753409154,0xc56f020479150795,0xd56f041791790791,0x791c56f8490a4161,0x1815d56f17912181,0x29f929879e56f179,0xa9147a2940975409,0xf202a921d0601206,0x8141021d9f56fc56,0x9647986812868121,0x6186181e91687927,0x56f210066ff56f81,0x6f404240207210ad,0x1021796179217916,0x921992140202066f,0x2182266f45956f21,0x6f29791392040579,0x91f9147987927916,0x3a81792796479867,0x61098127949e56f1,0x6f21b98121400921,0x6f214a12129b91a5,0x15929491b56f0185,0xa214a22932131525,0xa5961285900a24,0x95366f0828252079,0x20249a9294205255,0x7e90605971702408,0x5912179275905941,0x2690282027925079,0x3923959390299699,0x2708240824143959,0x2092a1593366f23a,1656318864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := az stop_W 172 [0xa62f7432f9152d07,0x25109cd8a8432510,0x884325c9109cd843,0x10b62f74325109cd,0x8432510c62f74325,0xa1d848c3251050d,0x2510d62f748c3251,0x2f74e62f32510743,0xe1d25107432510f6,0x748c46d2510748c,0x10172f74072f3251,0x748c3d951074325,0x32fa107099ad3251,0x984272f32510748c,0x32f910748c325103,0xad79ad325108748c,0x2510372f73251088,0x1d7432510472f743,0x3251d1d743254a1d,0xa743251d1d8a742a,0xc91d1d743251d1d0,0x7ea43251d1d74325,0xd1d5a743251d1dba,0x4349251d1d743251,0x1d5970943251d1d7,0x43251d1d8743251d,0x1e2d743254a1e2d7,0x3251e2d8a742a325,0xe2d743251e2d0a74,0x43251e2d74325c91,0x5a743251e2dba7ea,0x9251e2d743251e2d,0x970943251e2d7434,0x51e2d8743251e2d5,0x743492acd107432,0xcd1059709432acd1,0x7432acd1087432a,0x2bcd10743492bcd1,0x7432bcd105970943,0x3251087432bcd108,0x461e325100a8d10f,0x510870961e325107,0x43553d022d661e32,0x22d8cb3251022d7,0x7a51022d74327a51,0x107432572f510732,0x510772f74672f325,0x74d3d251022d7432,0x872f7496d251022d,0x3d951022d7432510,0x22d74323c1022d74,0x2e91022d7432fa10,0x2f7432f91022d743,0x51011e8843251097,0xa74354a153d07432,0x9153d07435153d08,0x7435153d0ba7435c,0x153d0743495153d0,0x435153d059709435,0xa72f7435153d087,0x19d325c910743251,0xb72f719d34925107,0x25c937d107432510,0xd10732537d10ba73,0x537d105973492537,0x8d8432c72f510732,0x72f5107432510ec1,0x8432510e72f7432d,0x25107432510ecf4d,0x32510082f743f72f,0xec74e1d2510ec74,0x3d9510ec7446d251,0x39ec8432fa10ec74,0x432f910ec7432510,0x5107471e325c9108,0x71e251087471e492,0x1e743251081e5a84,0x51081e8744925108,0x510743250182f642,0x2510382f7432282f,0x1074325482f10743,0x251d2d074325582f,0x8327a51d2d07cb3,0x682f709325c91d2d,0x32510782f7432510,0xf10743d951d2d074,0x23c1d2d074325882,0xd07432fa1d2d0743,0xf91d2d07432e91d2,0x32510d5d982f8432,0x7432510d5dd00f84,0xd410f84a82f32510,0x510b82f7432510d5,0x843254a10d5d8432,0xd5d8432510d5d8a,0x92510d5d84325c91,0xf7432510d5d88434,0x51089e7432510c82,0xd84383d54a107432,0x325107ac43251050,0x74383d5108a7499e,0x5c9107432510d82f,0x325c91071d84383d,0x5107432510e82f74,0x82f325107aca2d32,0x87434983d51074f,0x2510092f74383d51,0x107ac43251039843,0x192f25107ac432f9,0x1d8432510292f743,0x10b6d7432510b6d7,0x4328dd1071d74325,0xe107432afd1071d7,0x32b7e108743492b7,0x108743492c7e1074,0xf325c9108432c7e,0x43f10f25105a84e1,0x251074325392f107,0x32510592f74492f3,4]
theorem stop_l_7_13 : ae true stop_T 7 stop_d_7_13 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1086 [0x92169163024a04a,0x66f6532370605303,0x41a1211a41a74824,0x3490275080490252,0x7824982686876978,0x892493524909f929,0x9432f92969268249,0x289249249343295,0x2520949449522942,0x8295940466f44908,0x91432828e9082862,0x3838516369353282,0xc60f202959042048,0x6f8566f248402452,0xa500a40404766f66,0x6f29034243020400,0x2499049920966f86,0x6f0325a66f432908,0x60f2092029c66fb6,0x4090e66fd66f452c,0x24d9294a92428482,0x76f8f66f24824d9,0x248280a20a24176f,0x79290a7942479424,0x942824990a499242,0x376f4825276f4392,0x4092829476f850f2,0x42824092676f576f,0x8d76825776f43929,0x92876f464092826,0x825976f43921824,0xa76f10920296978d,0x2120092424091469,0x6524091542543921,0x6f566f82420160f5,0x6f666f28298a46f6,0x6f766f8217171607,0xa25984171e94617,0x12ea215479472072,0x793a4866f7927929,0x9499282969966f82,0x76fa66f392990249,0x6f8279976f776f42,0xf827978d46376fb6,0x282968dfb476fc66,0x948d46576fd66fb9,0x64676fe66f4a4b92,0x9093051344a29694,0x59506490306b76f3,0x6049010102490201,0x3205262102024901,0x5262f40f025952fa,0x21d76f023c76f060,0x359121591e76f596,0x9602030939140536,0x22a1209143294901,0xf76f020252020603,0x9360490140119706,0x3295739109392324,0xa49322a493249549,0x322a12d20f493233,0x3a2c76f4913d7032,0xb76f0939090f76f3,0x9cb490249560d76f,0x23801720202e76f4,0x3235014011924315,0x347a297215251631,0x63621a6321302a90,0x13121816e9168248,0x5931213239143232,0xa121b921324863f9,0xaa086f5320656214,0x63092186f65aa243,0x3040413f930f9690,0x892321737061286f,0x6992132486f6386f,0xf49246949049974,0x91615915951246bd,0xc901920286f79215,0xf5919cd0f2d9586f,0x1249586f52495286,0x2699192099799159,0x9706075917216171,0x5d59892909290940,0x3f1264959f5d892f,0xf162686f52125281,0x2620921215912786,0x9894971952092969,0xd0f2686f09386f20,0x6f49210486f5919d,0x29082959892cb78,0xf92f09986f886f23,0xb86f09aa2aaa86f4,0x6ad86f091c86f669,0x9265f209aa09892,0xf6296942886fb923,0xf02649e4fe86fed0,0x92ffd0f592962986,0x9294282594ae4ff,0x92182409258d464,0x62072109296988d1,0x90a921947a219240,50107531498106]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := az stop_W 211 [0x85d7432510692f7,0x5c910885d8327a51,0x5d7432e91085d732,0x2f325107432f9108,0xd8432510892f7479,0x39d8a843254a1039,0x25c91039d8432510,0x884349251039d843,0x510b3e743251039d,0x7456d325c9108432,0x251087456d492510,0x8432510992f7456d,0x79d07432ca5179d0,0x425179d087449251,0xca7d8432a92f5107,0x2b92f5107432510f,0xfc8432510c92f743,0xfca1d843251050d,0x32510fc51d843251,0x92f743d92f251074,0xd32510fc7432510e,0x5d8a2d32510fc727,0x9510fc7432510fc6,0xfc8432fa10fc743d,0x2f910fc743251039,0x1074f92f32510743,0x1a2f51074320a2f5,0x74325102a2f7432,0xd251087449d49251,0xf743a2f325107449,0x105a2f74325104a2,0x74325106a2f74325,0x10a7d743257a2f10,0x742510a7d8744925,0x9251074325108a2f,0x439a2f251074ed34,0x7ae7432510aa2f7,0x7405e32510743251,0x1018d74325ba2f10,0x3251018d59734925,0x101a84ca2f325107,0x3251015e74325f2d,0x3984325da2f1074,0x5ea2f1074325f2d1,0x432510b7d25e8432,0x510f84fa2f325107,0x100b2f7432510b7d,0x32510b7d85e84325,0x7432510b7d1b2f84,0x10b7d84325102b2f,0x432510b7d8434925,0x88432510b7d59809,0x510c7d8432510b7d,0x432510c7d7473d32,0x1059709473d25107,0x3b2f325107473d25,0xb2f74325104b2f74,0x26b2f51074325105,0x5107432510cce743,0xf5d5105970942f5d,0x874325107b2f742,0x8b2f25107ccd3251,0xde74325109b2f743,0xbfd3251074325102,0x5107432510ab2f74,0x2a5d510870932a5d,0x92d84bb2f3251073,0xcfd5107432510c1d,0x74325101ac1d8432,0x31dc1d8432510dfd,0x432510dce7432510,0x510743251039c1d8,0xa321004d7432cb2f,0x4d8ea4321004d742,0x4deb8432ca5100,0x432510db2f743251,0x50e75ed34925107,0xea4321072d743251,0x72d742a321072d7,0x251072d597349251,0x60e64324a105b73,0x74324a10dcd74321,0x101bd64324a1011d,0xd84324a1025d7432,0x1037e843254a10e0,0x3eb2f2510743254a,0x65d7493d254a1074,0x54a10e3d84254a10,0xa84325fb2f107432,0x5107ce743254a101,0x39843d954a107432,0xc2f510743254a10,0xe7432570e05b7432,0x5b1c2f8432505b95,0xe4325105b8432510,0xd74325105b4cd88c,0x2c9105b74325104c,0x5b84325105baa843,0x5105beb8432ca510,0x88094325105b8432,0x3210a1d74325105b,0xd642a321051d742a,0x2a32c91074321057,0xe0d82a32c9108709,0x5102c2f742a32510,0x742a32510e3d8432,0xd2510742ae1d2510,0x43c2f32510742a46,0x101a84325104c2f7,0x42a3d9510742a325,0x25107092ed325107,0x2a3251039845c2f3,0x8dcd72ed32510874,0x4325106c2f732510,0x8c2f84325107c2f7,0xd9c2f843251050d,0x1050d30e84325105,0x251050dac2f84325,0xa7432510bc2f743,0x1050d5a74321050d,0x843251050daa8432,0xdeb8432ca51050d,0x3251050d84325105,0xe743251050d88094,0x432100a7432510b4,0xae7e8d3251087e8d,0x87d3251074325108,0xd8a787d325108709,0x327a108a74321080,0xd0d8a7327a108a64,0x432d4d108a743210,0x5107432510e0d8a8,0x3d25108a743cc2f2,0xae74251065d8a749,0x510e3d8a84325109,0xa74325101a8a8432,0x510398a843d95108,0x3251080ddc2f8432,0xf843251080d01e84,0xc2f743251080dec2,0x21080dba7432510f,0xd843251080daa843,0x80deb8432ca51080,0x43251080d8432510,0x3d743251080d8809,0xb32ca5107432510f,0xcb34925107c]
theorem stop_l_7_14 : ae true stop_T 7 stop_d_7_14 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1592 [0x87e976821a601a78,0x6b9288d76b970427,0x4324a296958d194a,0x403501503296469,0x6f65310960779359,0x93391403967912f8,0x90172021a2ff61f7,0xf907947915279297,0x147927923a791702,0x9025912179479179,0x9439071791070a17,0x2498923217921792,0x2132132137928915,0x49f86f0156179209,0x2047a2d90d925912,0x206a50a9604010a1,0x4169469096f20a91,0x45162196f5212071,0x1482101a01a07141,0x9072161757171710,0x3714169296f41076,0x396f524820321536,0x5199914214169462,0x4f4fd2f1999020bb,0x925428c5f0496fbe,0x710469141946826,0x419040562420169,0xe4f4197454192519,0x407460407079c5fc,0x71414296f096f140,0xc93b02a564146145,0xa0843b2d9c9024a9,0xb15678596f103a01,0x19919973b32a55a3,0x20991796f01696f2,0xb896fc7d2e6d3ca0,0x96f3b052a5996f43,0xb96f3b2720480f6a,0x2071f06a421480f6,0x9d9212106ad9c9d9,0x1fd96fc96f4171fc,0x4e96f2bc5fc96f27,0xf7371f296f96f262,0x526212521ca12d96,0x4821414691520a6f,0x9591a6f514018402,0x471f70106f141646,0x7592a6f7cc5f4e6d,0x13213707606872a4,0x3a12021414623a6f,0x91412969594a6f52,0xa6f70a7027570a12,0xf06a6f20f4f571f5,0x670769082542dc5,0x6f591f4fc7d671f7,0x6168a6f592a7417a,0x2521ca105a6f1414,0x4f0896f771f42021,0xf37454597ec5f42f,0xf2a6fe96f996f896,0x2a96f57871f567a6,0xf4f971f7ca013d75,0x1f96fa96f04045f3,0x6f1414cb59b96f54,0x6f3a6fb96f9a6f20,0xa6f040510508148a,0x591410459ba6f04a,0x7150ea6fda6fca6f,0x5363154020404150,0x969195254e920321,0xe2f190202a11951,0x21694191fa6f236f,0xf1b6f281dfa6f421,0xa4084512b6f29fc5,0xa6f048d208406908,0xf0d5fc23fba6f02a,0x3b6faa6f0580f1b6,0xf04d23f84b6f2459,0x81d02029248021d5,0x6f148d212b6f2902,0x4f4fea6fda6f12ca,0xf19119ca6f16755f,0xe0f2490f14595b6,0x4121855f25f4f141,0x4040414166b6f292,0x4941412949414140,0x2414591414149067,0x9591904194040486,0x259192d5f4190646,0x140414145914148a,0x94e9246597141414,0xf2049a9060b0560e,0x63d5f0e23f607b6,0x8b6f790a9050a96,0xf06044b4d5f0a94b,0x9211d50d0a9499b6,0x6026065d5f71077,0x6b018b6f7b6fab6f,0x1516b52560206d5f,0x40f20306f16b1512,0x3fcb6f0202bb6f06,0x152062a9067d5ff2,0x6f11d71517054904,0x752fb6f06eb6f0db,0xc6f8d5f0c6f40392,0x620230a92c6f601,0x7bb6f09d5f401092,0x2867690707cb6f0,0xc074c6f23c6fbb6f,0xd5f07033f02590f7,0xf5c6f2927f56f02a,0x202645c6f0206c6,0x297520a904046c6f,0x9d71feb6f3204070,0x2902026929fb6f5,0xa92290290620272,0x81f1c6ff71f3204,0x902020295932c6f4,0x2064020221d40216,0x515a32027202640,0x9449038000d50303,0x20dc90d97c6f21d,0x1903198c6fd90c91,0xb6f0150169050520,0xc92bc6fac6f9c6f3,0xec6fdc6f5b6fcc6f,0xf150715150c95020,0x3150c90d6f020fc6,0xd6fc9021902c9d7d,0x363012140c902d91,0x2d6f1a24f3216915,0x91d4d6f723d6f713,0x2e92141469422d6f,0x19291e2f19291921,0x2870f419d7d7f4f4,0x6f3b6f0242141694,0x1ac6f20103d6f69c,0x26d6f1e94d6f291d,0xd6fe96bc6fe92121,0x18210418d6f01867,0xdc6f5b6f19402124,0xb29026810136ec6f,0xfc6f294971714053,0xd6f5271029494164,0x400d6f32e2f12490,0x91d6f31940d92c93,90424699751842084,0xa605a05a106867ac,0x5087030df5f9d6f1,0x6ad6f3c6f0181051,0x1bd6f1a7a1a01060,0xfcd6f02067150714,0x56d4021c2d375dd6,0x9021afd6f060ed6f,0x53630421060e6f01,0x281f5a363201515a,0x30d7381f1e6f32b3,0x29082977927837]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := az stop_W 196 [0x510f3d7cb3251087,0x7cb325100ae7cb32,0xb5107cb32510d2f0,0x7cb32510aa7cb32a,0xd25107cb321ae510,0x743251024d7cb396,0x7a10ba64327a10ba,0xeb732ca7a510732,0x34927a5107327a51,0x51059709327a5107,0x1e7327a51087327a,0x2f7a5107327a5100,0x7327a51024d7321d,0xd2f07327a5102d2f,0xa5104d2f7327a513,0x7327a55d2f107327,0x51d7327a5106d2f,0x32ab7a5107327a51,0x14d0a7327a510aa7,0x4d3d32100a743210,0xa8ba70932100aba7,0x32510e0d0a832100,0x1074a2d325100a84,0x325103ae7432ae25,0xa7432510e3d0a84,0xd25100a74e1d2510,0xa74325101a0a8446,0x510390a843d95100,0x747d2f325107432,0x3210a1d743273e51,0x7432510a1daa8ea4,0xa1d880932510a1d,0x732510a1d8743251,0xab51074325108d2f,0x484d2510aa7484d2,0x51087484d4925107,0x74325104de7484d2,0x1051d7093251051d,0x42ab51051d7ea432,0xdaa743251051daa8,0x9251051d74251051,0xd8743251051d8844,0x251051d873251051,0xabe6432c91011d74,0x7ea32c9108743210,0xf25107432c91025d,0xaad325c9107439d2,0xe0d8325c910f4d7,0x2ad2f51074325c91,0x84325c910e3d843,0x9101a84e1d325c91,0x7432510d9d74325c,0x5c9108743d95c910,0x709325c9101a8092,0x5c91070932510d9d,0x935c91030d7093d9,0x398432bd2f51070,0x5c91039884325c91,0x11d732e9c9108732,80444562486967264,0xf7423e3251074325,0x10dd2f7432510cd2,0xea432510e0d84325,0x25107eaa2d325107,0x32510020f74ed2f3,0x5107ea4325103984,0x25100e2f743fd2f2,0x432511e2f025d843,0x7d7432510f7d25d8,93781948860879119,0x43e2f32510743251,0x4d5a74325104e2f7,0x251014daa8432101,0xd7432ca51014d843,0x1014d88093251014,0xe73251014d874325,0xd32105a743251080,0x874325105e2f74d3,0x96d25107396d2510,0xa743210d0dba7093,0xe2f5107432d4d10b,0x732510f4dba74326,0xe0dba8432510aae,0x43251039ba843251,0x98ba832510020f87,0x32e9108ba7325103,0xd8432510d0d7e2f8,0x251074efd32510d0,0x510d0d120f84efd3,0xd8432510120f7432,0xd0daa8432ab510d0,0x2ca510d0d8432510,0x8843492510d0d843,0x51048d8432510d0d,0x43251048d7440d32,0x7440d325108e2f8,0xd251087440d49251,0x84325109e2f7440,0xd4d107432ca5d4d1,0x7425d4d108744925,0xbe2f743ae2f2510,0x32510e0d5a843251,0x5a727d325105a74,0x510e3d5a8a2d3251,0x84346d25105a8432,0x1a5a84325105a92d,0x43d95105a7432510,0x95a843251031d5a8,0xce2f251074325103,0x107432510de2f743,0x220ff4d8aad34925,0x32510220f7432510,0x74325ee2f10f4d84,0xf4d5973492510f4d,0x432ab5101a832510,0xbfa107432ab3c107,0x7432ab510398432a,0xabf9107432abe910,0x32510e0dfe2f8432,0x8432510e0d0f2f84,0xf2f8432510e0da5e,0x2f2f7432510e0d1,0x3492510e0d843251,0x59809432510e0d84,0x10e0d88432510e0d,0x74325103f2f74325,0x51003e727d325108,0x8709a2d325107432,0x5101aaa8a2d32510,0x743251031daa8432,0xfa10aa74323c10aa,0xa743251039aa8432,0x2f910aa7432e910a,0x10744f2f32510743,0x251068d8435f2f25,0x43251068d7493d3]
theorem stop_l_7_15 : ae true stop_T 7 stop_d_7_15 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1634 [0x64d048a4622e6f02,0xa3e6f363421e6f34,0x3581f5a3203430d5,0x8d02b8a061e6f32b,0x24863681f034e6f1,0x81f29595e6f02948,0x783730d7881f4847,0x6752512908297792,0x7981f670202a757,0x6fe2d6d6f78456f7,0xfe9212121716267e,0x3d9e6fe96e968e6,0x2021271710717102,0x9167171717071710,0x61ae6f071041517e,0xe90618291710418,0x4f6dc2d74d710151,0x747e94647590be6f,0x787e9068107dce6f,0xd1414e965998d010,0xee6f8161701259e2,0x15a105a1041e915a,0xe978170c2d15a18,0x7d767e9786710706,0xf707c81f04fe6f70,0x9068e2d8d6f78656,0x1681810e9f06f01e,0x718787e9768181e9,0x1741e91671717171,0x71710418610f6f07,0x6181010787e90681,0x141591f6f0410e90,0xfad6f3c6f0125904,0xe6f2069028e6f7e6,0xf020e9205c6f7209,0xfbd6f7a4048a46c6,0xf721212401f6f5e6,0x757fc072f6ffcd81,0x2752cd6f5762972,0x6fcd6f3427e81f67,0x81f593a4dd6f59ae,0xf3137083a73a787f,0x4091f0486be6fed6,0xfce6f73a459fd6f3,0xe6f091909742191,0x95904fc4098d2e6f,95691529108231430,0xf34f6f3f6f710105,0x15707f6f6f6f75f6,0x407070707078a070,0x8f6fe2d0706f6f12,0x505060636f10e907,0x41549f6f29021201,0x98714154af6f2049,0x78a0bf6f82105106,0xf91d7672bf6f7486,0x50df6f29cf6f2bf4,0xf6f171402170d187,0x7191873a749717e,0x7159e9048a040212,0x40f31717169ff6f1,0xf4f5f6f1324f6f16,0x1934f6f13cf6f13c,0x371319211921007f,0x6f1462927132df4f,0x291d1107f212126f,0x9013a4df6f27f6f1,0x1704904647490294,0x21249717ef6f9f6f,0x97370a6072079917,0x97ca769192519071,0x171472145fef4f71,0x194171a8d4172497,0x7f41971070307f59,0x7f4005f598a19740,0x742105f591971950,0x407f205f59197194,0x3a59043a4507f742,0xff6faf6f17070742,0x4614e2da8d98da8d,0x160b15359148f6f1,0x315363613305f632,0x3234b13405f4b131,0xa315050632945436,0x141452607f513533,0x9121412912141214,0x2ca12162707f5295,0x8290695901214121,0xc9202141b9c92024,0xc9807f5251416b6f,0x12026aa07f5907f1,0x7fc96b6f2c9391f2,0x9053295031ea7310,0x7f319305301506,0x5ac07f020b07f319,0x308a03071375150,0x1405ad07f707f023,0x7ff07fe07f030210,0x506905060e903a01,0xf133f021206906a0,0x43680f117f0796a5,0x17f3281d317f217f,0x83a2902692908721,0x7f3007f192e92904,0xf81d020101217fb0,0x2040294902902317,0x4903e2f1249c07f5,0x707f09060c07f3b2,0x7f29e913170d07f,0xb8df07fe07f0410e,0x459b8d02017f1403,0x17f617f517f99641,0x19401922d50d1917,0x4559526605f422d6,0x190ba0817f196296,0xa8e91050150508ba,0xf192917f1964040b,0x19671510a415a17,0x421196192019ca02,0x17f52190c9b17f21,0x10c9151c95d17f6c,0xd2691fc9591f202,0xa1219e17f2c9194d,0x1914154f17f2121c,0x7291707404824659,0x4159164027f11958,0x9145919012914541,0x17f5914191193b15,0x190a41591412a4a,0x9961931021202192,91639095412068755,0x4027ff17f1910419,0x2903215363295181,0xbb0914009109140,0xf029045041510902,0x42a2f34549029127,83301833989695816,0x291414141415404,0xb1a52a5227f42949,0x92a5327f29a3b013,0x9161523bbb513b18,0xd3fa2f9009109216,0x27f89f92a20939e7,0x7f52320627f527f4,0x7f13f91321827f72,0x21021414a27f5992,0xfa43a2f289298914,0x22a4b27fe7d2805f,0x421412ad27f4c27f,0x4a2f152b27f3532,0x527f02041427f089,0x27f02484e27f2959,0xf109218f27f12496,0x9727fb914c27f927,0x24141d27fa27f295,0x40904941249827f0,0x3921052908296469,0x37f526a27a2f06a,0x1f39256a39140396,15343431561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := az stop_W 193 [0x51087493d4925107,0x4325106f2f7493d2,0x65d87449251065d7,0x432ca5101a842510,0xc107432ca51031d8,0x432cafa107432ca3,0xe9107432ca510398,0x8432caf9107432ca,0x2f8432510e3d7f2f,0xe00f8432510e3d8f,0xf325107432510e3d,0x2510e3d610f849f2,0x3d8432510af2f743,0x10e3d8843492510e,0x1d32510320f84325,0x2f7432510320f74e,0x51039eb8432510bf,0xeb7432e910eb7432,0x4925f6d07432f910,0x3d74349250e4e743,0xf32516b743495102,0x43492cf2f1074420,0x92d74349210df2f7,0x92d59743251520f,0xd732510892d74251,0x51092d7093251092,0x43492ef2f1070942,0xf074349210ff2f7,0x3f1074720f32562,0x492103f107434920,0x743250820fd5e743,0x20f1074349516de0,0x20fb20f74a20f329,0x92510203f843210c,0x107434923c107434,0x93492510743492fa,0x1085973251085970,0x7434925103984925,0x92f910743492e910,0x9880949251087434,0x92e9108734925103,0x39883492f9108734,0x7432e91087432510,0x49251087432f9108,0x5107434925101a83,0x84325108b74349d9,0x951070934925101a,0x34951030d709349d,0x8b734925108b709,0xb7325108b6093251,0x425108b644925108,0x6d70943258bd07,0x2528d101a8094325,0xa84325101a07d843,0x95101a7432d95101,0x88435101a30d743d,0x58bd01a74325101a,0xe8432501a06d7432,0x1aeed84325101a9d,0x25101a5ae8432510,0x74325101a60d843,0x210bde709432ade1,0x325101ad07d80943,0xf0743d95101ad74,0x9510d7e743d951d2,0x743510d7e30d743d,0x1030d743d9528d10,0x3d951007d743528d,0x874351007d30d74,0x93251031d743d951,0x5103980932fa1060,0x709432e910709432,0x510398809432f910,0x8709425103970942,0x42f910870942e910,0xd074323c1ecd0709,0x303f597432fa1ec,0x43210403f5974321,0x31d74323c1031d7,0xd8d51031d8432fa1,0x74321031d7fe7432,0xdcde84321031de5e,0x51031d8843251031,0x1073251031d87432,0x51aed08432fae20f,0x4323c1aed074323c,0xed074325fa1aed08,0x323cfa107432fa1a,0xd597432d8d3c1074,0x23c10859743210c4,0x3c108743210c4d63,0x97432d8dfa107432,0xa1085974321059d5,0x10874321059d632f,0x59832fa1086432fa,0x2e91059743251039,0xb597432f91059743,0x8325108b87325108,0x1085973251039859,0x8732f910859732e9,0x510398598425108b,0x8597425103959742,0x42f910859742e910,0xcd0874325d6d087,0x8743217d10874325,0x1e5d60d743276d10,0x7432e91060d74325,0xe5d088432f91060d,0x2e951e5d08432e91,0x1e8432e91e5d0743,0xe5d08843251e5d09,0x32f91e5d07432f91,0x3f8743210503f874,0x2703f10874321060,0x1e7432803f108743,0xe910a1e74325139a,0x98432f910a1e7432,0x39b1e8432567d103,0x251039e7e8432510,0x398432e910398843,0x2e910397432e9510,0x884325103991e843,0xf910398432f91039,0xe8432f9103974325,0x51039843251039c1,0x2103910d88432d1e,0x98843210391c8843,0x39bb884391d5103,0xb8843510bb874351,0x3f1039832510396,0x251039a03f843259,0xd74325103910d843,18019793168]
theorem stop_l_7_16 : ae true stop_T 7 stop_d_7_16 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 1724 [0x5237f4137f272171,0x750250f90872141,0x49717437f1337f29,0x7f73757179a2f375,0x1297792783740d53,0xf151897129493717,0x717171717337f137,0x949290290637f129,0x2317937437f237f2,0x690636a029593b53,0x737f892090f9303b,0x9206a421937f837f,0x83209896a091400,0x71737f0989092029,0x7f0271212837fb91,0x18218a37f124993,0x182b37f010108101,0x7d238db37f028902,0x3212996d02020238,74467809450695549,0x21829428c37f2891,0x262102d37f10c37f,0x7f82e37f1820d37f,0x829082890e9201e3,0xf37ff37f2902e921,0x3202129ca0202e90,0x9120212121ca1f2d,0xf2d09242141f2d2,0x2690412141261214,0xb9121413b1da1d20,0xd024214146912a1d,0x203a2421414612b1,0x212e13f1da2f2128,0x2f2969262347f521,0x20e5f3905ff13fea,0xf202822942072120,0x40b2f547f447ffa2,0xf647f294b05f2a6d,0x447fc05f2b6d41b2,0xa0847f2908747f24,0x547fd05f42b2f28,0x47f02747f647f459,0x829b47f0a47f429,0x404233f023f3b2f,0x321212123f124248,0x9e47f1d47f72c47f,0x1371223f74b2f132,0x9f47f24959312717,0xf157f307f3057f23,0x93839357f339257,0x193419434157f493,0x3413949193257f63,0x41357ff47f345b2f,0x2936b2f19326a141,0x923534195057f339,0xa3445f237b2f1933,0xfc8d392447f407f3,0x335d21092657f557,0xf32aa33934936495,0xf757f36329b2fa91,0xab2fb91f30939857,0x93757f493934f35f,0x4c91f3857f607931,0xc8d0bb2f13949393,0x30920a57f957f393,0x34305b57f434cb2f,0x9013039c57f31319,0x7f43194194019041,0xa377d23bc57f13b5,0x59323bdb2f1933a6,0x3929324935929241,0x4274591412592359,0x73e5f025f4195419,0x1973a45919342759,0xf41973a591957459,0xf327425974e5f125,0x414f57fe57f59d57,0x30382d0308a03421,0x7d17d04e5d067f8a,0x3ae93a48a2488a36,0xda2d2093903fa419,0x167f3f2dd57f09c8,0x59b9557f2f7d27d4,0xd37d419292de57f4,0xbf57f4590657f208,0x14109f2de8dd8d2c,0x7f667f567f467f12,0x1a8db2d313867f76,0x692e8d1714162d8d,0xb66c03967f019141,0xc0693a67f0347d01,0xf9696c0357d09b4,0x6903030f964c0303,0x83b67f030440d060,0x103c67f030716069,0xb013c67f06070f97,0x7f3b67f069030309,0x20d67f17030304d6,0x141f67fe67f347f0,0xa277f177f077f032,0x40402492498e903,0x8270702802480403,0x707070702872717,0x82780740d377f707,0x67f967f3696c0297,0x7f2303030377f1bb,0xf8577f30602e9047,0xb31930777f1b0677,0x83838626f6b5f301,0x1b3537fe27f1b03,0x1d462977f02877f3,0x12425e5f34877f08,0x67f364c029490717,0xf230067f707c67fa,0x7070376902908a77,0xf27f7038378309b3,0x2c77fb77f067f30,0x7f1296991d12d77f,0x12e77f023a1212b7,0xc77fe983a4e9f77f,0x7f0904e9241e9041,0x70d77f977fe67f34,0x2f67fb923203f40f,0x2225f7087f291d76,0x8290296981d02027,0x7f02029a77f477f0,0x7f29387f287f5918,0x187f44c2f2e9007,0xf403e77f177f077f,0x77f1277f287f2487,0x42e90387f2587f4f,0x87f787f12687f320,0xf987f687f623f128,0xfc87fb87f1317a87,0x7f787f213e87fd87,0x7f1a87f887f27198,0x935f635f2097f3f8,0xf409242141197f46,0x5fb924091397f297,0xf024214146916273,0x2421414691612835,0x20914097f2497f09,0x14597f297f596a1d,0x7f4397f197fb1d24,0x14121410a1d24169,0xb92b9797f1b92014,0x92c9b96b948c1b91,0xf0897f12b9297d1b,0x414b9b1d141b9997,0xc0694a101a97f021,0x9698c120a7d104a5,0x965c41010914130,0x6916109340901404,0x9146916109240914,0x128d4497fb97f240,0xb91316f697f4b914,0x9201416f597f44a1,0xf09c97f249096490,0x1879f97fe97f2d97,0x914af6fb1d997f14,0x14141214d8db1d1b,0x10cb92b998db8d14,0x7f92d40a7f11c669,0x2121b92c92a7f11a,0xa7f121c4a7f13a7f,0xfa1d0987fd8db8d5,0x14e8da1d10141f17,0xc4a24a4140404142,0x7fcb6a7f161c4690,0xc59120208a7f17a,0x7fe8d121aa7f9a7f,0x137fca7fba7f15a8,0x6c2f4109414c27f,0x3f62d1da7f4467f1,0xfea7f41567f4b982,0xa7f456e5f72dfa7,0xb7f1da7f667f6a7f,0x7a7f1a7f17e5f090,0x9506fea7f14767f,0x8a7f2a7f10949c6d,0x9487f506f923f1fa,0x90b7ffa7f12867f0,0xf1b7f24909649520,0x7fc97f09879092b7,0x7f5949096490923b,0xa31f6b7f5b7f094b,0xcf8d9b7f1f8d7b7f,0x7faa7f9a7fab7f61,0x7feb7fdb7fcb7fbb,0x7f14a494a10c7ffb,0xc7f13c7f2c7f4a1c,0xf2c0f11901925d04,0xf467f335fd25f7c0,2951]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := az stop_W 44 [0x91c843216e510398,0x3210391c74325103,0xee84325103926e84,0xd510397432510393,0x743251039bb84391,0x3977d84351039bb,0x432510396b843251,0x136e874325121e87,0x7432b03f10874325,0xd0e1e7432c03f108,0x32e910e1e7432567,0xd107432f910e1e74,0x2510f5e88432f967,0xee88435106e08743,0x32ede10874325106,0xb1e7432fde10874,0x2f910b1e74325f1e,0xe07432e91f1e0743,0x5107ee88432f91f1,0x7432e910e7e7432,0xe910c1e7432e9f91,0x87432d1ee9107432,0x2e97a108743210fb,0x108ee8843210fb63,0x7432f91091e74325,0xef9107432f910c1e,0x64321062d87432d1,0x51046e884321062d,0x874320ee1087432,70393569]
theorem stop_l_7_17 : ae true stop_T 7 stop_d_7_17 := ap (nl := 1896) (nx := stop_x_6) (aA stop_P_7 520 [0x911c5c7f4047b7f,0xc7f4f8d7c7f06c7f,0xac7f690cf8d9c7f8,0xcc7fbc7f4a7f3a7f,0x7fb96b94ec7fdc7f,0x7f2d7f1d7f0d7ffc,0x75d7fb94c94d7f3d,0xa5f283f433f5995d,0x10cc87f567f726ff,0xc7f1c6d46d7f8c7f,0xf9b7f1c7f094109f,0x6d7f1d7f0d7f42c7,0x5f40989452a09c6d,0xd7f1d87f667f090b,0x1ad7f099d7f8d7f7,0x7fbd7f1091093d7f,0x7ffd7fed7fdd7fcd,0xc7f13c7f0949090e,0xd7f9c7f2d7f5c7f4,0x91091e7f9f5f6a4,0xfdc2f8c0f3c0f1bb,0xf767f435fe25fa23,0x1902e7f09c8d0e87,0x4e7f093e7f21e7f7,0x209867f1895d7f03,0x917e7f6e7f455e7f,0x919e7f8e7f409240,0x2409146916109240,0xf092409146916109,0x7fb95914ae7f25e7,0xa1b91be7f48e7f6e,0x24a14619e7f7e7f4,0x92159490ce7fbe0f,0xf6c97f092cbde7f4,0x59621d97f3232ce7,0x93259121591de7f,0xe97f312141ee7f62,0x97f0242141469162,0xf25242141469162f,0xe7f49ee7f0414ae7,0xa59212b914b9412b,0xe7f209024a24a144,0xf59fe7fb9121410f,0x59d2d141414140f7,0x121f7fb914e94614,0x14141414d27f14cb,0x797fb91698c12914,0x67f1b964a7f3a7f1,0xf706ff55f725f141,0xe91595a7f897f587,0x3f7f6164142f7f14,0x96f7f5f7f14f7fb9,0x65fe4dcb4fbb4fb,0x1b9616b968f5fb91,0x20087f167f1b91b9,0xf01420417f7f6209,0xf7f04140f7f597f7,0x24941237f492d128,0x7f0465c429494141,0x4104aa7f9a7f59a9,0x5969f87f806f8e5f,0x4a7f5fb5d04a0404,0xf637f4594a594a04,0x7f1f7f1094040a37,0x9162ba7fb912148f,0x612ca7f024214146,9698546379]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16) ++ stop_d_7_17)
theorem stop_l_7 : ae true stop_T 7 stop_d_7 := (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17)
def stop_x_7 := ag stop_d_7
theorem stop_n_7 : 3220 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[1,0,2,4,8,12,3,5,9,14,6,15,7,22,10,17],[11,13,16,19,26,20,23,24,25,21,18,33,28,27,38,34],[39,43,44,36,37,40,31,30,35,42,41,1238,1468,53,46,45],[52,60,79,47,56,74,69,1241,1460,1461,1462,1925,2028,71,72,59],[48,54,63,57,70,49,80,1222,1223,1447,1453,1454,1744,64,85,3179],[3183,555,556,557,558,746,748,770,771,1237,1239,1240,1439,1445,1446,1465],[1478,1479,1494,81,1649,1710,1717,2155,3177,3178,3190,464,465,466,467,468],[469,470,471,472,473,474,475,476,477,517,525,535,538,665,691,745],[747,761,762,763,856,861,866,873,945,966,1020,1021,1022,1031,1032,1091],[1227,1228,1235,1236,1458,1481,1519,1527,86,87,1658,1659,1671,1833,1834,1876],[1921,1924,2160,2161,65,100,2948,3010,96,84,76,92,597,650,670,673],[682,685,902,927,950,953,960,962,1273,1361,1432,1435,1438,1444,1448,1449],[1450,1451,1452,1455,1463,1480,1736,1737,1738,1743,1745,1950,3187,3188,3189,3254],[3350,89,67]]
def stop_d_8_0 : List (List Nat) := az stop_W 57 [0x10b8d7431e325107,0x7d03f43251074325,0x4a10dc843251056e,0x842a32510dc84325,0xdc0a8432510dc8a,0x4325c910dc843251,0xdcba8ea432510dc8,0x32510dc5a8432510,0xdc843492510dc84,0x2510dc5980943251,0xd177432510dc8843,0x64320ad106432582,0x3526d106432105bd,0x2d106432502d1074,0xd643251001d74250,0x32532d1074251001,0x1036d732532d1064,0x1083251036d64325,0x2d108a843254a82d,0x325c982d10843258,0x108432582d10ba84,0x582d10843492582d,0x32582d1059809432,0xb1d7432582d10884,0x254a10b1d8432517,0xd8432510b1d8a843,0xb1dba84325c910b1,0x492510b1d8432510,0x9809432510b1d843,0xb1d88432510b1d5,0x64326bd10643251,0x86e32510743217bd,0x251074325154d074,0x743251fcd070fe43,0x32507b74322c507b,0x7b8ac432507b748c,0x325107b843254a10,0x4325107b8a842a]
theorem stop_l_8_0 : ae true stop_T 8 stop_d_8_0 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1273 [0x173190f475343571,0x309490f390f290f3,0x504040501590f609,0x790f609009690f61,0xf6990f01890f601,0x1409583691b90fa9,0x242521d90fc90f09,0x2e90f1a690f21524,0xa0f21f90f1a590f,0x2a0f194a26211a0f,0x269194a4b29194b1,0x43a0f61944a14b19,0x903e94e94b4a0f19,0x90a0f3e95a0f064e,0xa0f4be96a0f4194e,0x4bf94b8a0f64b467,0x927f99a0f64b4f91,0xf4b194bf923203f,0x3a143a4ba0f194aa,0xa0fda0f19ca0f619,0x191a0f8193a5194e,0x90b0f8c9fa0f4194,0x820190fc94b2965c,0xf4191b0f4bc96c92,0x63b0f2b0f464b6a0,0xa0f4b0f6416316d4,0x615b0f61916d4644,0xb0f6ea14bea56b0f,0xfa0f4b63ea4b6197,0x14a949b0f648b0f6,0x64a9c9419ab0f4a9,0xf4a9282890f7a95,0xbb0f190a20b196aa,0x3990f290f690f191,0x19591960a44b4192,0x961639967696196,0x9464b2b0fcb0f699,0x6165961999db0f69,0xb6fb0f46d909eb0f,0x9d9080619d90c0f4,0x32c0f1c0f5961961,0xc0f43c0f4b590f59,0x196596c0f4b5c0f4,0xa90f6390f3592759,0xb0f3b0f59232b90f,0x107c0f17a6196198,0x17a17a9c0f308c0f,0x17930bc0fac0f17a,0xf15151dc0fcc0f3,0x291d0f0d0ffc0fec,0xd0f4d0f3d0f2d0f1,0x7d0f46d0f1b91b95,0xbd0fad0f9d0f8d0f,0x1b91b91dd0fcd0f,0x309009ed0f315045,0x1e0f040e0f01fd0f,0xf3e0f2e0f314304,0xf46e0f1b915e0f4e,0xae0f9e0f8e0f17e0,0xf1de0f4ce0fbe0f,0x309ee0f3150450ac,0xc0fac0f1fe0f1909,0x73041f0f040f0f0b,0xf4f0f3f0f2f0f31,0x7f0f46f0fbc0f15f,0xf0faf0f9f0f8f0f1,0xb91b91df0f4cf0fb,0xef0fed0f31534521,0x1f24321ff0fee0f,0x1f201f314101f240,0x1f1b91501f401f30,0x901f801f1701f460,0x1f4c01fb01fa01f,0x1fe01f091584091d,0x91409011f83691f0,0x11f4091211f111f0,0x11f1511f411f0913,0x6c04a4191711f46,0x929054811f045194,0xf0f0e0f0db6d0f8,0x3089611f690c01f2,0x9450134911f01079,0x92905379f93a11f8,0x1f0f1e0f34c7d0f8,0xc940c930711fd01f,0x54b11f045c940bc0,0xce0f05c8d0f89290,0x9011f80001f2cf0f,0x1f89450134030408,0xd0f89290530363c1,0x1fdf0fde0f326d9,0xf030a4301930091,0xf08aad0f0a2d0fec,0xf2e0f31d11f01ed0,0x63030111f201f2f0,0x437999e11f6cc0f3,0xf993d0ffc0f7999,0x1f3f0f3e0f36bbd,0x79130931f11f3093,0x901346399021f399,0x91221f04121f0d90,0xf0d0f030dc0f1938,0x4e0f3bbcd0fd94d0,0xf5931309401f4f0f,0xf359ee0f31343321,0x593591521f794421,0x5d0f1d0f79379593,0xf0f5e0f39add0f59,0x17a1379211f501f5,0x721f1621f791917a,0x93921f791821f319,0x4a419b21fa21f317,0x9196979892945454,0x93f94f9437931948,0x9f9389f9389c21ff,0x892945454c94c937,0x9389921fc98204c9,0x638964ea47934341,0x400a0b0193436389,0x9630a4319313430a,0x21f3994399439977,0x21f3997999d21f6a,0x1f8934643d94399e,0x21f193d9863891f2,0x31f59359435943b,0x79593591131f7943,0xf129137959359327,0x5531f431f331f231,0x31f831f731f631f1,0x1f31730405040509,0x309009c31fb31fa3,0x404050e31f1d31f,0x1f041f0149f31f15,0x1341f241f0900914,0xf01541f441f0e31f,0x1941f841f741f641,0x914909140958369,0x41f1c41fb41fa41f,0x6041f2152424252d,0xf1f41f6d31f2e41f,0xf621151f051f2d41,0xcc1b9151351f2251,0x751f651f551f451f,0x1b9e31f1851f601,0xb9951f601460ccb9,0xb51f1b9d41f1a51f,0x1ccb946d51fc51f4,0x61fb9f51f6e51fb9,0x50290501161f04a0,0x51f04ab91926904a,0x61f604a1019b51f4,0xf0410e9504361f02,0xe94cc0e9051f3461,0x95561f010460e940,0x661f60f910f9b90f,0x1f0f9230f95029f9,31707953605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := az stop_W 51 [0x107b84325107b0a8,0xa4325107b84325c9,0xb5a84325107bba8e,0x4925107b84325107,0x598094325107b843,0x25107b884325107b,0x50e4d64325a90643,0x99741b325107432,0x7f1d432510743251,0x321062974325104c,0x2510768432162964,0x1968432510679843,0x4325106898432510,0x32510684322c1067,0x684325106ec848c,0x325106fc8ac43251,0x21067432106c1d74,0x674321060a742a3,0x84321065a7ea4321,0x5106aa8432ab5106,0xeb8432ca51068432,0x3492510684325106,0x659809432510684,0x9643251068843251,0x6432a91067432102,0x43206e4d6432a906,0x321067432106cdd7,0x106743210699741b,0x74321064c7f1d432,0x4321067974321076,18019785063]
theorem stop_l_8_1 : ae true stop_T 8 stop_d_8_1 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1765 [0x1014b943a4861f04,0x1fa61f19961f603a,0xc19151f803a504b6,0x1c61f0c90401940c,0x90c9280c95029050,0x10c9d51f551f0c9b,0x1f35b564606040c9,0x4cc1a4d61f641644,0x1e61f605b46361f,0x7c1016b96ea5f61f,0x40606060ea502960,0x1414b94a94071fa9,0xa95a94a90171f4a9,0x4a94cca9282541f7,0xf231f0196761f4a9,0x41f01271f00a631,0x51f190ab90601923,0x331f760605900a0e,0xf6a31f399731f696,0x61251f609741f641,0xb91a699371f69909,0x6099471f69946099,0xb96d909571f01659,0x60d91771f671f016,0xb31f0d9831f431f0,0xf871f5960606841f,0xb9a71fd31f593971,0xd71fc71f4b71f059,0x531f7590659e71f0,0x92941f359931f259,0xf59351f259a41f35,0x96060f51f951f851,0xf181f081f1f71f5b,0x1f481f5b9381f281,0xf881f781f1681f58,0xfc81fb81fa81f981,0x91ff81fe81f15d81,0xf0e9291f5e9191f0,0xfe9401029491f391,0x40134313e9503591,0xf7791f691f691f53,0x104931349991f891,0xc91fb91fa91f3539,0x903a40d91f309009,0xe91f53a40419102,0xa1f0549f91f3a49,0x903a1f092a1f1a1f,0xa1f6a1f5a1f4a1f0,0xf9a1f03a8a1f5197,0xda1f5ca1fba1faa1,0x91f5fa1fea1f193a,0x2b1f3a1b1f00b1fe,0xb1f05b1f4b1f3b1f,0xf569b1f8b1f7b1f6,0x9cb1f63bb1f5bab1,0xf540913825109290,0x9109493909509db1,0x969a942fb1feb1f0,0x20c1f5a942469122,0x1f690a1f2492a949,0xa952c1f69d91f21c,0x25c1f4c1fa93c1f5,0x8c1f527c1f696c1f,0x1f5269ac1f9c1fa9,0x2692a92a920c1fbc,0xfec1fdc1fcc1f291,0x1f291f5f71f15fc1,0x2d22d13c1fab1f8a,0x9172d62d052d42d3,0x2d182d4141414152,0xe2dd2dc2db2da2d9,0x1f102a5029050f2d,0xfbb1f9a1f391f008,0x29029050ed1f14c1,0xd012690fd1f10150,0x1f1e1f010e1f0122,0x5040290503e1f12e,0x9021502902905010,0xaa1f491f0181f106,0xf4e1f0132d05c1f3,0x522925206e1f15e1,0xa1f591f2281f125a,0x7e1f1216c1fcb1fb,0x8e1f25229229252,0xe1f21210e1f42d21,0x3296953be1fae1f9,0x2946296956125694,0xde1f0ce1f1691569,0xf369381f16918069,0x6917c1f690969ca1,0x91fe1fee1f69152d,0xc1fda1f51540f1f6,0xf2f1f1f1f291aa18,0xf1f65f1f14f1f3f1,0x1f89454019319146,0x4894891419c1f37f,0x4694214689294aa5,0x5aa290aa0548f1f0,0xf601426909f1f891,0x1f36914601894ac1,0x9141af1f894569ea,0xf89294aa56946948,0xf1f24cf1f6901bf1,0xf1f25aa292aa154d,0x28942fa1f321420e,0xf002fff1fba12424,0x2f215154202f102,0x1f529e91f54402f3,0x9e1fe92903d0e9bc,0x4e9aa2910e94ee1f,0x929ba0602fe904e9,0xf902f05802f702fe,0x295c02f29b02fa02,0x3a29129aa13d293a,0xff02fe02f295ba29,0x1f5481f45112f012,0xe1fae1f03adb1f69,0x212f3a04194193af,0x12f512f0412f312f,0x5b6290c1f0b1f546,0x212923d64e1f1e1f,0x2aa29161a61a21a6,0x2f262129ba25b25b,0xa9295295912f2981,0xa2a929129aa33d29,0xf4545c12fb12f29b,0xe1fa9509791f5581,0x424a94a96925e1f2,0x1f102692a92a9269,0x91f0ba5d12f05068,0x29058982d021b1f8,0xe12f25202020ba50,0x12125ba292ba15ba,0x991f324921781f89,0x2192d213b1f2b1f2,0x881f8980212f602f,0x24921ba5f12f2521,0x2521a2d2124b1f39,0xf312f702f2ba5229,0x5ba122f2ba120022,0x20222f25ba292ba1,0x125b1f321981f891,0x302412f802fb2d89,0x2f052e81f190a81f,0x6b1fa91f0a1f0532,0x52140195f1fc2d02,0x9720202029050290,0x69f81f9969b81f36,0x969fa7b1f3691b7,0x6422f69fa0969569,0x6e1f3e1fd2d62d69,0x1690622f522fbe1f,0x2f99694141699669,0xfa69512f902ffa30,0x6922969fa2964569,0xf05026901691722f,0x290501405009822,0xc81f30692105029,0xd069309b80091f19,0x690402fd90196e2,0x2f125d91f922f252,0x92522922925214a2,0x191f592d81f32726,0xa9b1f8b1f2b91f32,0x1ff2d72d2592da2d,0x12fa02f2596f1f0f,0x80d1295202da2da6,0x22f5154b0da0d90d,0xaa1aa1aa151032ff,0x2f232f132faa1aa1,0x632f6532f1432f33,0xf832f732f51f71f5,0xfb32fa32f1aa1932,0x32faae32fd32fc32,0x42f242f142f042ff,0x2f642f542f442f13,0x15a42f942f842f74,0xd42fc42fb42f1515,0x2f052ff42fbae42f,0x21ba151515252f15,0x36d291f5452f352f,0x2f752f0e9652f36d,0xf952fe9290103d85,0x9aac52f10b52fa52,0xf0e52fd52fe9aa0e,0xba0162f062fe9f52,0x2f362fe9ba262fe9,0x762f662f562f0546,0xb62fa62f962f862f,0x536de62fd62fc62f,0xa0aa19113d03a290,0x5baf62f3aba03aa,0x372f272f172f072f,0x772f672f572f472f,0x22f8a1f5972f872f,0xf03aa72f36d732ff,0xae72fd72fc72fb72,0xa182f082ff72f193,0x82f482f382f282f3,0x2f882f782f682f05,0x6d46da72fab1f598,0x82f6c82fb82f5b64,0x6212296123de82fd,0x216aa6161a61a21a,0xba212ba25b25b2aa,0x2fb62f6f82f26212,0xa929246d5092f257,0xa9aa2aa691233d69,0xf69072f2ba2a9ba2,0xf5292f69e62f2192,0xd652f832f032f3c1,0x92f2492f392fa946,0x92f792fa9692f695,0x502692a92a92698,0xa32f22d1290503d,0x392fb82fb72f752f,0xc92fb92fa92f143d,0xa2ff92f56d19d92f,0x43d13a2f2a2f66d0,0xa2f6a2f5a2f04a2f,0xd1502913d058a2f7,0x2fba2f076d9a2f43,0x32f132dea2f86dca,0x2fc82fc72f852f0b,0xf0b2ffa2f043d149,0x92523d2522b2f1b2,0x2f952f2c32f42d12,0x2f53d1592fd82fd7,0x26b2f656d25b2f4b,0x53d4a2f17b2f676d,0x9b2f28b2f62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := az stop_W 49 [0xc321067432106897,0x21067432106ec748,0x67432106fc7ac43,0x7432106aa7432ab1,0x32106eb7432ca106,0x3210674349210674,0x687432106597094,0xe743296e51074321,0x2b6e5107432510a6,0x51084325108fe743,0x22dd5108434922dd,0x4322dd5105980943,0x251074322dd51088,0x7432c0d5107443d3,0xc2d5107c3d432510,0x7984325107298432,0x5101929843251029,0x9743251029898432,0x2d1029743210f0d2,0xa74324a10297432f,0x2c91029743210298,0x2984321029ba743,0x251029aa8432ab51,0xeb8432ca51029843,0x9251029843251029,0x9809432510298434,0x5102988432510295,0xe102974321066432,0x32e03f10297432d6,0x297443d32102974,0xd43210297432c0d1,195]
theorem stop_l_8_2 : ae true stop_T 8 stop_d_8_2 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1623 [0x53d15692933d6956,0xcb2f66d6bb2fab2f,0x1fb2feb2f86ddb2f,0x72fa52f69d32f52d,0xc2f53d1692fe82fe,0xa43c2f2c2f1c2f60,0xc2faa519b52f891a,0xf6191aa1792f6894,0xc2f7c2faa6c2f5c2,0xfaa9c2f1aa1aa158,0x92f601aa4bc2fac2,0x91aa4cc2f601aa18,0xdc2faa5f72fd52f6,0x6fc2f1ec2faa1aa1,0xa12d2f1d2faa0d2f,0x4d2faa1aa153d2fa,0x2fe52f21aa415d2f,0x42f82d12621aa108,0xff52f0ba56d2fba3,0x2f7d2fba1ba12182,0x2fba29d2f01ba18d,0xd2fbd2fba1ba15ad,0x62f2ba442f92d1c,0x1ba1382f282f162f,0x42fa2d1ed2fdd2f2,0x2f2ba1ba5fd2fba5,0xe2f0e2fba1482f36,0x3e2f2e2f2ba1ba11,0x2f5e2fba154e2fba,0xf462f2642fb2d16e,0xdc2d02621ba1582,0x2b42f19742f532f8,0x562f072f057e2f05,0xe2f0156d00a2682f,0xaaa190c2f0a2018,0xa212ba2fc2f19aa0,0xc0d63d02020a010b,0xfee2fde2fd0d73d2,0x2d62d73d263d0fe2,0x42f99842f66990dd,0xf662ffa352f9969c,0x95b62f6569fa6782,0xf6a2f5a2f990f2f6,0x1c2f8b2f60b2ffa2,0x6d613f2f2f2f1f2f,0xaa616996994f2f18,0xfdd2f999d2faa616,0x6f2fba5f2f9962e2,0x18f2f99ba6167f2f,0x83d6fe2fee2fde2f,0xda3dd0d93da3d93d,0xfdf2fcf2f0583dc0,0x66d05ff2f572fef2,0x16aa0aa61003f0d9,0xd63d0ba103fd9ba0,0xa0de2d0f0d83d6e0,0x2fd90d42f19942f6,0xb2f7a2f0d9696045,0x2fed2fd90619d961,0x3f83d663d0d963e,0x703f252603f503f4,0xa03fe62f903f803f,0xfc03fb03f5976d25,0x259ba259aa2aad03,0xd73d2f0da3d93dba,0xf632fb0df2d72de0,0x2f762f2e42f59a42,0x2da2da982f882f86,0x99b2f22b2f8a2f59,0xc2f5c2f3c2f2c2f5,0xd73d25925920d2fc,0x3f503f403fa3d93,0x90097e03f012916,0x13f0013f701f03f7,0x9309213f3129171,0xf413f31291313f19,0x13f6e03f21291513,0x3f621713f6213f26,0x13f091291913f281,0xc13f091291b13fa,0xf01e03f00a80d019,0x67606700a3201d13,0x13f6413f013f90d7,0xf7990961e13f6098,0xd909050467601f13,0x3f0a0d86060023f8,0x7574759606513f11,0x97590123f759213f,0xc13f37913f2b0d75,0x23f0f9cc1f29f967,0x423ff950105323f2,0x3f293410413f9403,73349942169714514,0x9309723f34391749,0x50dc1f2919823f00,0xfa23f923f04a5010,0x410d23f29c23fb23,0x23f294194194a417,0x974a490f23fe23fe,0x3f7090097033f044,0x967070333f233f13,0x95433f090eaec1f2,0x533f2940913ea410,0x9109493929092909,0x9c9833f733f633f0,0xf20c9501050fc1f2,0xb33f290a33f8933,0x292820c94c941841,0x9490c33fd33fc33f,0x23fe33f033f0492c,0x43f8082804f33f8,73467876658463730,0x1402a02a923f223f,0xf80243f101502a50,0x12a02a0122d01343,0x579040505040443f,0xf323f71087504040,0x5a07070132d03a23,0x3f423f5a12525a56,0xf18933f20433f6b2,96363768588617027,0x5a743f18142d2107,0xa43f15a6943f843f,0x581848585848b43f,0x1807c43f81584848,0x81a33f8098c23f38,0xfe43f8d43f18152d,0x41b33fd23f414f43,0x3f253f153f053f41,0x3f6a129157960135,0x80753f653f553f45,0x3f523f295296c457,0x43f04ab3d5151953,0x94194a41745d43f7,0x3f953f546a74a541,0x57070c53fb53f7a5,0x7f95154c3d5f9529,0x3f29f53fe53f546a,0x43f843f0f9d33fe2,0x63f74f94f907f9e,0x9529bc457070163f,0x3d515c92909623f2,0x94184508943f0c9d,0x56a8c9548c90c94c,0x563f804463f363f,0x295863f763f663f8,0x6a8ea5164e3d5ea5,0x3f29529b63fa63f5,0x61a6ea60eac33ff2,0xe63fd63f60c63f80,0x6a4073f04010f63f,0x6a504050182d0707,0x173f7476a7807070,0x273f8756a46a146a,0xf7192d7123749712,0x373f84812c63f563,0x18233f39849816a4,0x53f6a5848581a2d8,0x3f8486a870063f8b,0x807856a46a146a47,0x3f1b2d818333f381,0x390203190163f8c5,0x32033f04573f040,0xb500b0a01400bc2d,0x6a100b00b040500,0x4043f80977969787,0xd2d62d673f747097,0x773f8a43f443f76,0x7475d63f663f8779,0xf0407801873f7475,0x4040501404009973,0xe2d0808038080850,0x3fa73f7478080808,0x4747579b73f17482,0xf20633f377920757,0x3f79597f2d72d143,0xf863f763f7f43fb4,0xde0d15158f63fe63,0xfc73f414d0dc0df0,0x73fe73f414141d73,0x9079601183f083ff,0x83f283f6a1296a12,0x78016a1583f483f3,0x783f96d96dcc1f29,0x1c3d983f883f0f9,0x4179b83fa83ff95,0x6a0106a74f94f941,0xf70704d83fc83ff9,0xf193f093ff83fe83,0x73fdc1f29393f293,0x10519493f96d96dc,0xf693f593f04ab3d0,0x194a41741893f793,0x3f046a74a6a04194,0x93f7b93f0a93f799,0xf297070e93fd93fc,0xeaa6da6d493fec1,0xa501e3d1a3f0a3f6,0x2a3f804104161a6e,0xf3a3f60186a0106a,0x93f6a3f05a3f4a3,178144655679]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := az stop_W 55 [0x7297432c2d10297,0x9743210297974321,0x2102989743210192,0xc29748c321029743,0xac4321029743210e,0xb1029743210fc297,0x974321029aa7432a,0x21029eb7432ca102,0x297434921029743,0x4321029597094321,0xe325107432102987,0x10743251f8d074e6,0x251f6e07500f4325,0xd843492510bad843,0xbad59809432510ba,0x32510bad88432510,0xc843254a100c84,0x25100c8a842a3251,0xc84325100c0a843,0x325100c84325c910,0xa84325100cba8ea4,0x25100c84325100c5,0x8094325100c84349,0x100c884325100c59,0xed64326ed1064325,0x420d325107432107,0x2513b07420d25106,0x32510742513b0643,0xb0733d32510633d4,0xd83251db0643251d,0x1042d843254a1042,0x251042d8a842a325,0xd843251042d0a843,0x1042d84325c91042,0x251042dba8ea4325,0x43251042d5a843]
theorem stop_l_8_3 : ae true stop_T 8 stop_d_8_3 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1381 [0x83fa6dd73ffc1f29,0xc9d3d01050c9a6d7,0x10aa3f89a3f8a3f0,0xa048c90c94c94184,0xfba3f993f06a8c96,0x80da3f804ca3f393,0xd0400b3ffa3fea3f,0x3f883f022d1504c3,0x2b3f1f3d02a02a59,0x6d195b3f4b3f3b3f,0xab3fc6d8b3f7b3fb,0xb3fcb3f0f3d1bb3f,0x5b3d04fb3feb3fd,0xd71c3f0d6d7f3d14,0x983f7132d3c3f0e6,0xc3f70f3d1070693f,0x3f4e3d65a75c3f04,0x93fa83f5a42d1564,0x4d9a3f8a3f0a3f67,0x6d9c3f8c3f7c3f10,0xc3fd6dbc3fac3f6b,0x3fec3f6dc3f04d1c,0xd1485d3d840d3ffc,0x3fc6d62d3f1d3f04,0xd3f5d3fe6d4d3f3d,0x3f893fb83f852d16,0xf67d3f04d1aa3f1a,0x41414ad3f9d3f8d3,0x41cd3fbd3f476191,0x3fed3f4dd3f14141,0x41414147960141fd,0x2e3f7961e3f10e3f,0xe3f414141413e3f4,0x17966e3f1415e3f4,0x7076a47e3f6a82d,0xa19e3f8e3f6a16a1,0x6a14ae3f6a707016,0xa92d1ce3fbe3f6a1,0x3f16a1da3f2a3f76,0xe3f6aa2d1ee3f7de,0xd93fc83f86a16a4f,0xa16a11f3f0f3f6a1,0x4f3f6a3f3f82f3f6,0xb2d16f3f5f3f6a14,0xf3f16a1e93fd83f8,0x19e0dc2d08f3f67,0x49f3f0400a00b00b,0x6d00a00b00b993f0,0xd3fdc3f01af3f01b,0x1e3f19400a4190a7,0x106abf3f0a6a6e3f,0x7f3f2f3fde3f0a0,0xfb0d34d24da0d14d,0x4d14d104f004fff3,0x779f0dd2d62d34d2,0x4093f64ea3f3a3f8,0x7db3fcb3f99204f7,0x4f8d3fec3f64c3f,0x6164616799e6d613,0x616504f404f6a874,0x4fff3f604f176a,0xdb0d54d744d6104f,0xf904f0444da0d654,0x4c04fb93fb04fa04,0x461d04f0d9c6d029,0x14d06a8d96a01640,0xde2d090d44d680d,0x3feb3f0d9808068c,0xd0ee3f80619d965c,0x4ff04fe04f44d614,0x14f214f114f74701,0xd6d7294414f393f3,0x947479614f514f59,0xd54d796a7596a75,0xf2d72d80d34d24d9,0xfa3f5a3f4a3f7d0d,0xc3f597fb3f590b3f,0x797ad3f9d3f0d3ff,0xf3f3f3f779597959,0x4fe04f54d34d24d8,0x4f714f3151014ff0,0xa14f309009914f81,0x9009c14fb14f0151,0x14f0151e14fd14f0,0x151224f124f024ff,0x51524f424f324f09,0xa14f2624f6b14f21,0xf2824f62151724f6,0x1a24f01e0d219924,0x96202021902b14f0,0xf14f6714f399f0d6,0x90961824f609024f,0x6999c24f67b24f69,0x4f01026099d24f62,0x60d950290d909e2,0x6124f814f0d9c0d,0x29259a14ff24f212,0x224f3d0d25926252,0x259259924f324f2,0xa2072524924a54a2,0x307be9034f23a24,0x34f7be93cbe97bcb,0x2e9234f034f7be91,0x2f9492f952334f7b,0x434f2f92032f92e9,0x4f7b217b3a8b3a7b,0x7b3a734f2634f53,0x34f434f7b3a88b07,0x2c9252492c95c98,0xfa34f2c9934f2c92,0x1a327c34f234fb34,0xb11a25b7b4925b32,0xea492ea527b27b27,0xa2032eae34fd34f2,0x492a94f34f834f2e,0x972a9144f044f2a9,0x930a4920a27ba92a,0x44f2d920a2030124,0x31b9931b99769992,0x4fc34f991b991b99,0x244f991b7b27b2f3,0x2d99bd964d9b64d2,0xf2644f544f7b444f,0x3080d99964d21744,0x49844f64d2d939b0,0xf2944f5925949259,0x593259299b44fa44,0xc44f1291844f2592,0x4f15f44fe44fd44f,0xf0354f254f154f05,0x5754f654f554f454,0xf854f31730405040,0x9c54fb54fa54f954,0x4fe54f1d54f30900,0x4f264f164f064ff5,0x4f664f564f464f36,0xb9a64f964f864f76,0x64f0491504040501,0x4fd64f09009c64fb,0x174f074ff64f01e6,0x1491474f374f274f,0x74f774f674f574f0,0x4fb74f1a74f974f8,0x49f74fe74fd74fc7,0x384f284f184f084f,0x84f684f584f484f1,0x84f09884f8321497,0xa84f094914940959,0x84f1d84fc84fb84f,0x94f194f094ff84fe,0x9494f149394f092,0x42521b9694f1594f,0x2794f6b64f215242,0xf994f21894f6d54f,0xfd94fc94fb94fa94,0x4f0a4f6f94f21e94,0x4a4f3a4f12a4f21a,0x8a4f7a4f6a4f5a4f,0xca4fba4faa4f9a4f,0xf04afa4fea4fda4f,0x54f02502905010b4,0x4aca4fe84f2f64f4,0x504e920202049212,0xf0dc1074f554f0e9,0x4f994fe9f84f31b4,0xbe90dc0e92b4f0da,0x2f953b4f01260e9c,0x4f654f025029f920,0x2020ea4f094f217,0x8b103a44b4f0102,0x504196b4f205b4f6,0x194f8274f754f03a,0x8b0dc0fa4fa94f3a,0x2905017b4f0c93a,0x884f2484f264f025,0x20898b4f0c9b94f,0xf2364f3252460202,0xc1c94f209584f374,0x25b2dc265b9b4f6d,0xea5ab4f012601249,0x64f0250296049212,0x202d94f609684f4,0xcb4f2a94bb4f2126,0x74f2564f72524a90,0xca9e94f984f784f4,174381]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := az stop_W 56 [0x42d84349251042d8,0x1042d59809432510,0x843251042d884325,0x2517797432510779,0x9107843251079743,0x64325b90774325b,0x32510727e84325b9,0x2509a64325079a74,0x78432510735d843,0x510797d8432e6d51,0xe8432510745d8432,0xb51077432510741,0x7697432510769843,0x6b84351069643510,0x4325106b74325107,0x325107cc43251078,0xd7432510755d8cc4,0x251073a843251055,0x251774325103a743,0x84325101978490d3,0x2c51078432510789,0x784325107f0d8432,0x25107ec848c32510,0x7fc8ac4325107843,0x325f2d1078432510,0x10784325107c1d84,0x42a325107843254a,0x1070a843251078a8,0x784325c910784325,0x25107ba8ea432510,0x107843251075a843,0x4325107aa8432ab5,0x107eb8432ca51078,0x7843492510784325,0x9425107709432510,0]
theorem stop_l_8_4 : ae true stop_T 8 stop_d_8_4 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 2146 [0xb4f01054fc44f219,0x2574f854fb64f01d,0x492120af94fa84f,0x4f696d44f7620202,0x4f674f6954f39915,0x69909610a4f60977,0xb61b99dc6099eb4f,0x909fb4f010260161,0x492011c4f0c4f0d,0x54f0d9254fe44f06,0x60d91a4f609874fa,0x9259d54f2c4f2120,0x495c4f4c4f23c4f5,0x3354ff44f2592659,0x84fa74f974f2b54f,0x101202590592a4fb,0xf101018c4ffc19ec,0x3d43d01ac4f309c4,0x37a01084d1374d1f,0xec4fdc4f1931707a,0x301d4f0d4ffc4f10,0x7173073131792d4f,0x5001d1a4d94d391,0x19093092b3150404,0xb21d3173001d111d,0x4f11918941917a1e,0x7a317a1bd4f319ad,0xa17a101191017a19,0x617a197a19102a07,0x4cd4f018c4fdc4f0,0xfd4f1ed4fdd4f040,0x3e4f2e4f1e4f0e4f,0x4f6e4f5e4f194e4f,0x7aae4f9e4f8e4f7e,0xf0be4f12b3fa92f0,0x97a0de4fce4f1dc4,0x191ee4f197a11901,0xf4f0fe4f107a197a,0x4f3f4f2f4f11f4f0,0xf7f4f6f4f5f4f04f,0x3f4b92fed1fb98f4,0x4faf4f8c4ff6d13b,0x4fdf4f41cf4fb9bf,0xf1105f005fff4fef,0xf505f405f305f205,0x5f19805f705f605,0x5f0a05f1010f6d9,0xd05f101014c05fb,0xf1b9f6d1610e05f3,0x115f015ff05f0ec4,0x5f0415f315f1215f,0x5f815f715f615f51,0xb15f0ec4f1a15f91,0x5fe15fd15f01c15f,0xf225f125f1025ff1,0xf625f525f425f325,0xfa25f925f825f725,0xfd25f1940c25fb25,0xf19f25fca0101e25,0xfcd4f135f035f9a1,0x335f4a05235f0f05,0x535f192690435f20,99053920318780576,0xf0735f70504235f0,0x790a35f8935f835,0x2a02a102a0e902a,0xc35f1950b35fe92a,0xf0e35fca0101d35f,0xf145f045ff35f923,0x345f04115f194245,0xf8645f545f0445f7,0x40845f3a02a19745,0x5f945f0ca10197a0,0x215ff90dd4f89a4,0x5f20b45ff9345f05,0x5f0f9621f02690c4,0xf45f1910e45ff9d4,0x255f1907d101055f,0x5f0ca101ed4f355f,0x1fc4f0555f119245,0x35f335f00e4ffd4f,0x14907d1b45f445f7,0x5f855f755f655f19,0xfc4f1b55fa55f95,0x5fe55f01d55fc55f,0x102a01165f065ff5,0xf10d4f365f265fca,0x545f835f23e4f1e4,0xd4f1565f465f21ca,0xf1ca1ca1ca1ca100,0x5f865f1ca765f665,0xca10caa65f01ca96,0xd65fc65fcab65f0,0xf2e4f1919c4f1d4f,0x1315fd05f4e4fad4,0x45f935f435f0415f,0xf65fe65f191c45f6,0x375f275f175f075f,0xb3fc92f0721f8c0f,0x575f11d4f0475f14,0xf1911910775f675f,0xb75fa75f0975f875,0xf75fe75fd75fc75f,0xf243fd92ffd1f149,0x5f085f9c4f07d5b3,0x5f485f385f285f18,0x5f885f785f685f58,0x5fc85fb85fa85f98,0x5f095ff85fe85fd8,0xf19090395f295f19,0x95fca0101595f495,0x5f5e4f17d795f196,0xe65f20655f0a051,0xa1927d2a95f995f,0x131d37dd95fc95f0,0xa5f0a40b940a5f19,0x5f24905040405011,0x47d0493a5f21012a,0x56d01951d27d241d,0x1957d00d0200ab6d,0x2020a20267d190a2,0xd210d097d87d77d,0x15f7e4f36e4f9932,0x455f69869715f996,0x5ff65f855f99755f,0x3a95f995f0075f46,0xf351da7d17da7d09,0xf0b5f99367b3ff92,0x2a07a17afcb4d1b5,0xf60601ca1ca992a0,0x9601c990c6fb03b5,0x3b7d998b3f80a2f6,0x93869161d098b5f6,0x9ab5f83698409139,0x5f09109493940950,0xb5f3b19099a091bb,0x10c5ffb5f01eb5fd,0xb7d2c5f191c5fca0,0xf0955f80815f8e4f,0x3c5f19093175f565,0xd0905c5f60d94c5f,0x50929409109b9471,0x6d0681d094909109,0x83d908060d9c6d6,0xecb7da7dc7d09398,0x5f2aac5f017ac4d1,0xca1cadc5f0cc5fbc,0xfc5f1c0cfbec5f1,0x4f9e4f59ac4f2d4f,0x5f915fe05fae4fbd,0x9a55f745fa35f2a1,0x59375f2275fb55f5,0xc5f3c5f0a7d27d20,0xb3f2a2f821f9c0f4,0xf1d5f2d4f0d5f59a,0xf3d5fec5f05902d5,0xf91d5d5f592b24d5,0x48d5f252594247d5,0x25949259d5f24229,0xa209bd5fad5f1249,0x3b27d21dd5fcd5f9,0xb3f343f593a2f259,0xf59ed5f2ac4f17db,0x5f5921e5f0e5ffd5,0xf5e5f24e5f3e5f2e,0x592598e5f7e5f6e5,0xe5fbd5fad5f9e5f2,0x10be4f1ce5fbe5fa,0x5f30ee5fde5f475f,0xb20301d17301010d,0xb2ec096061d6b4d3,0x5a2af4fce4f174d2,0x60b5f2085f575f12,0xd4ded5f21d5f8b5f,0x60102a01f5f0f5f1,0x1795f0ec3f5f2f5f,0x5fd4d74d4a2f0e1f,0x4d0906f5f5f5f64f,0xd3b000dfc91dc4de,0x9f5f8f5f102a01d4,0xffccf5fbf5faf5f0,0xf4fde4f132c5fdf5,0xd185f675f169869b,0xfd5f2d5f091b5f00,0xf6ef5fd4d1310e5f,0x2a51917a3006fff5,0x1306f206f106f2a0,0x1e5f357d285f775f,0x12a406f197a1317a,0x6f606f2a506f02a,0x6f07a61906f806f7,0x6fc06f01b06f04a0,0x405014f06fe06fd0,0xf0101230385f1010,0x9189719141961016,0x97a2e5f319485f11,0x97a1961197a017a1,0x6f1010905f1917a1,72412834844569617,0x361193e5f30585f1,0x85f875f18946917a,0x416f7a04e5f367d6,0x7a07a131616f516f,0x6f7a061716f7a12a,0x16f7a1a16f916f81,0x2a7a1d16f0c16fb,0x26f19f16fe16f7a1,0x85f975f124217a30,0xf4f10617a1312327,0xa105226f126f050c,0x6f326f0ca101280c,0x726fca626f526f42,0xa26f0926f826f2a0,0xd26f0c26fb26fca1,0xfe4f17f26fe26f2a,0x2a1712821ca12a14,0xfdf4f19136f036f1,0x502905040105125,0x91192690885f20db,0x6f236f0ca10d25f1,0x9040536f4a436f33,0xb0a1d702a50225fe,0x5e5f3636f0985fc,0x6f02a10e92a02ae9,0x197a836f02a02a73,0x4f3a36f936f0ca10,0xc029050325ff90ef,0xf0f903230a85f204,0x2a1040c36ff9b36,0x6f0ca10c35f19105,0x94046ff36fe36fd3,0x8b0f4d70504425f1,0x2a0196e5f80b85f,0xfc90ff4f40146f3a,0x5346f246f050525,0xf80c85f205c05029,0x7a921f07e5f20ab5,0x46f0ca10c9406f01,0xf0c9646f02a546f4,0xf40f4f1a3846f746,0x2a5535f625f1ab15,0xf2a75f560f7c55f2,0x6f946f2a02326d85,0x6362a1e1f3b46fa4,0x1a12a0d46f2ac46f,0xb646f2a436f7a2a1,0xe46f2a0612a1ca5,0x17a056f05f46f05,0xf1a0005f302a0ca1,0xf2026d8029050725,0x1a038e5f20090e85,0x2a0256f60ea156f0,0x12a556f0456f356f,0x6f2aca12a17a656f,0x4fa97956f0856f75,0xf2a825fa9c15f41f,0x75f05d7d55f25d45,0xe1f79282a9f85f2b,0xa9016f2aa97a92a2,0xa56fa9156fb36f2a,0xca101105f19b56f,0x56f010f45f191239,0x10e56f1ca01d56fc,0x3066ff56fca102a0,0x1ca1272205f2f4f1,0x66f166f0ca131232,0xa282305f3f4f1392,0x566fca0466f366fc,0xa02a013912821ca1,0xa1866f0766f666fc,0xb66fa66f966fca1c,0xca02a01d66f0c66f,0x131076f0f66fe66f,0x21ca1282405f4f4f,0xf505f1961ca13123,0x13b0095f208a0925,0xe5f20bb5f300a090,0xaca10495f191199,0x93376f276f1cb1d0,0x99d15f605f35f4f9,0xbe55f1b69769a25f,0x77d06195f1bc75f6,0x476fad5f0930387d,0xb3f5a2f3676f576f,0xf4f5f9994d84d36c,0x17a16996fcb4def5,0x6fc36f736f536f7a,0x6f99e56f2a02a014,0x1ca1876f776fca16,0x5d6376f276f0976f,0x94d84d025d1c25d1,0xe15f996f4f69921d,0xe45f845fb35f635f,0xd75f665ff55f555f,0x5c5f697dd95fc95f,0xd76fc76fbd5fec5f,0x3e1fa21fcc0fe76f,0xf699db3f443f6a2f,0x699699161ff5f5f5,0x36f99726f6161699,0x6f256f6846f746f0,0x99966f086ff76fa5,0x1386f996286f186f,22917590]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := az stop_W 63 [0x1075974325107598,0xa108432510788425,0xd325108490d3254,0x490d325108a842a9,0xd106490d325100a8,0x843210fbd64324a,0x325108490d325c91,0xd32510ba8ea490d,0x8490d325105a849,0x325108490d349251,0xd3251059809490d,0x107490d325108849,0x2510f00f7451e325,0xf107984325107743,0x1079013f84325f03,0x3251079010f84325,0xf8432110f5107984,0x1079843251079210,0x79113f84325310f,0x2213f51079843251,0xd74325107960d843,0x3251079843251060,0xd869d432510769d4,0x1077d74325107977,0x415d325107984325,0x1bc797415d325107,0x8432510197984325,0x5107984325107989,0x32510f0d7984322c,0xc79848c325107984,0x432510798432510e,0x798432510fc798ac,0xc1d7984325f2d10,0x43254a1079843251,0x8a79842a32510798,0x325100a798432510,0x7984325c9107984,0x251079ba8ea43251,0x7984325105a79843,0x510aa798432ab510,0xb8432ca510798432,0x251079843251079e,0x7094325107984349,0x1079598094251079,17189]
theorem stop_l_8_5 : ae true stop_T 8 stop_d_8_5 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1437 [0xb5f1913b01010090,0xb19ca1586f486f0d,0xf9b0bb0b25f705ff,0xbe5fae5f19090295,98340485073537613,0x6f10d010135d686f,0x86f0161986f0d988,0xc15d6c86fd9b86fa,0xf15f7f4feba4d190,0xe75f765f065fd90,0x4d5f3d5f3b5f610d,0xa2f0b21fdc0fce5f,0x6d9019606d9eb3f7,0x66fb56f60136fd90,0xcf86fe86fd86fd9a,0x6f2a096f017ac4de,0xca1ca396f0296f19,0x38f4f59300cfb25d,0x72c25f59025f805f,0x395f2f75f9a165f2,0xf32c7d30320d2059,0x6f5f59359fb3f8a2,0x686f25d19590006f,0x2732905730496f7,0x3904050e9596f069,0x779696f013104e95,0x3929057903290f95,0x6f19896f3796f719,0x6f70734050a96f99,0xd96fc96f1513a8b9,0xf0a6f129f96fe96f,0x10c903a6f2a6f1a6,0x905074a6f0c950c9,0x7576360820c90302,0x6134315a6f37304,0x6f6ea57a6f6a6f39,0x47a939029050308a,0x757a97a909a6f7a9,0x6fc96f0192827374,0x9ba6f636aa6f390a,0x31ca6f1a6fd96f79,0x931c1d309da6f21d,0xf390b6ffa6f06130,0x392a6fe96f0191b6,0xf3b6f72b6f5931eb,0x59359d1d3592b4b6,0x6f6b6f33a6ff96f7,0x2534352b96f3217b,0xf2b309c1d38a3124,0x9150940916b6fda6,0x6f091836918ad1d0,0x2a501b9f6d01d17b,0x9b7d3b014907d150,0xa001d151d17d0900,0xa1cb1d0cfb012a02,0x1031791931014317,0x179b6f1913038b6f,0xf043919371437a13,0x3491f71bb6f3ab6,0xf019390395cb6f79,0xdb6f731987504cb6,0x23f3979eb6f05073,0x4193903fb6f74303,0x73071970fb6f750,0x71713170c6f13107,0x9149710193131349,0xc6f3093913917193,0xf4c6f713c6f2c6f1,0x7c6f37ec36c6f5c6,0xe7d3935979a2fd7d,0x3b94bc6f3191df7d,0x94dc6f2531cc6f34,0x92594935ec6f2432,0x5911dd7dc1d08d34,0x2593ec59d6d776d2,0x8d30d39273592723,0x1d19097c6f390191,0x4d6f393d6f2d6f01,0xd91c3fba2f06eb31,0xd9080171d5d6f090,0x9409509580840913,0x6d6f091094939290,0xf7d6f2b79091098a,0xfcad6f9d6f3918d6,0x7ca2fbd6f3093779,0x409109461d096736,0x6d1d094909109509,0x963fc99e6d786d69,0x3093901939873997,0xeb3139019bd6fd7d,0xa3c3fea2f019cd6f,0x3dd6f2131d013b00,0x343130a21930ed6f,0x3924050405023401,0x6f108a2104931349,0x1e6f3100e6f090fd,0xbd7d3e6f0e6f2e6f,0x1d1317ee5f4e6f12,0x6371d602b2397300,0x2125a2174d3b2009,0x6f13dd6f205d6f60,0xc6f36010706e6f5e,0xe6f1374d17e6f066,0x1d3093ae6f9e6f68,0xe6f39107012b3093,0x3969831ce6fad6fb,0xe6f313131ed6f309,0x34ee6f357471431d,0x6f73791313fe6f74,0xf2f6f043731f6f0f,0x6f310315043043f6,0x14193037905f6f4f,0x91317919b6f19317,0x936f6f1010193101,0x47f6f39791431311,0x6f39791318f6f343,0x6f34bf6faf6f319f,0x7913179134df6fcf,0x313131ff6fef6f31,0x875107f007f05010,0x70730307f207f710,0x287174507f407f74,0x1807f3707f607f71,0x905796f19907f717,0x430707307197072,0x1eb6f03104010575,0x293010401053979,0x9703979ab6f01395,0x371987405496f193,0x7c07fb07f19a07f,0xe07fd07f0504c907,0x313082082290505,0x17ff07f0f50f10c9,0x217f117f0c903070,0x434317f3957432a3,0x517f364e1f417f7,0x17f05617f0537303,0x303950293039037,0xa17f917f74817f39,0x7f17287475792a74,0x1f0d17fc17f779b1,0x101e17f7379a975e,0x4971713139171939,0x391313170c6f1313,0x7ff17f3949232821,88123196562295042,0x227f127f39f50f07,0x27f309327f309391,0x1627f527f3907014,0xf390193913139283,0xfb727feb390191b6,0x9312b1e6f309779,0xf3694d84d7fa2f13,0x791308d6f7d6f8e6,0x4d45d727f31827f7,0xf4d6f330d70c94d8,0x55d13130d2e6fcd6,0x994c3f70b2f6e1f6,0x161b27fde6f9e6f6,0x7f7313139979c27f,0x7f397817f3217f11,0xf45deb3e27f171d2,0x39037ff27f019aa6,0x45d390a4d1939019]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := az stop_W 62 [0x1087984251079597,0xcd64321cd1064325,0x94d4325107432102,0x51b0d0794d325106,0xbc83251b0d06432,0xa32510bc843254a1,0xa8432510bc8a842,0x5c910bc8432510bc,0xa8ea432510bc8432,0x10bc5a8432510bcb,0x843492510bc84325,0xbc59809432510bc,0x8432510bc8843251,0x1198974325101989,0x1984325108974325,0x256a019743256a10,0x9313f843256a0643,0x3250199b74325101,0x19b4d8432509b64,0x32f0e51019843251,0xad8432510198ed84,0x193cd8432510196,0x251019810f843251,0x198432510196b843,0xd325107412d32510,0x84325101960d8412,0x70d74325101970d,0x75d4325119743251,0x9f0d84322c510198,0xc325101984325101,0x19843251019ec848,0x51019fc8ac432510,0x84325f2d10198432,0x1019843251019c1d,0x2a3251019843254a,0x90a8432510198a84,0x25c9101984325101,0xba8ea43251019843,0x510195a843251019,0xa8432ab510198432,0xa51019843251019a,0x43251019eb8432c]
theorem stop_l_8_6 : ae true stop_T 8 stop_d_8_6 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1740 [85864789551691760,0xd45d39d9437f337f,0x18d390b1da4d1921,0xd95c3f1b2f060e6f,0x907f3903d9019306,0x91309312be17f390,0x7913e6f6d6f391c7,0x637f537f2c6f1c6f,0xe6f35972b2f021d7,0xf837f737f129137a,0x37fb37f15a37f937,0x37f8369e37fd37fc,0x490914095047f09f,0x9a81d247f147f091,0x47f547f447f347f1,0x947f1847f09747f6,0x242521247f09a47f,0x1d69a20963b21524,0xfd47fc47fb47f214,0x57f21057ff47fe47,0xf165d2357f257f61,0xf857f757f657f557,0x7fa57f65d257f957,0x4ae57fd57fc57fb5,0x6904a5029054a290,0x7f194ab57f20347f,0x67f0067f604a10f5,0x7f3836f0e9504e91,0xe90c57fb47fe944,0x36f0ab6267f0e9ab,0x29f9367f60f91966,0xd57f20547f30f950,0x193aab501467f0f9,0x19667f603a10567f,0xf803a504867f767f,0xab0e57fc47f19647,0x1a67f0c9967f03a0,0xf37f80c95029050,0x90c910c90c9d47f2,0x60962a5b5646060a,0x7f63b67f6ab1e47f,0x5bab6ab167f61c6,0x10ea5e67f01d67f6,0x50296077ff67f07c,0x9ab060f47f6090ea,0x77f0a96a9ab177fa,0x922aa95a94a90ab2,0x7a9057f2a9047f8a,0xf737f0196467fab6,0x7f33b0181d00ab37,0x377f190a157f2014,0x6837f760605900a0,0xf6090cfb99c37f69,0x699ab6063f86f257,0x41d016596099477f,0x7f677f0577f6d909,0xd37f937f060d9177,0xf60357f609b1d0d9,0xab977f0676f59877,0x659c77f0b77fa77f,0x9e37f259a37f7590,0x5965d259247f31c5,0xa6060967f267f593,0x7fe77f6d77f16125,0xd168691087f61f7,0x4d104d8153d21630,0xf287f609175d613d,0x3209131281632387,0x9409185d09109398,0x81dd1d0949109150,0x6162c09183691091,0x16163687f1648914,0x7f165a6216161612,0x87f61987f6887f78,0x4b87f21087f287fa,0x87f21d87fc87f242,0x6197f2097f6f87fe,0x543f14b2f261297f,0x397f5e6f0f5f7c3f,0x97f2497f621287f6,0xf897f797f6697f15,0x121b97fa97f21997,0x9d97f2c97f621212,0xf18c3f45b2f7e1fb,0xb9087f28d6e6f1f5,0x7f1a7f0a7f41f97f,0xf5a7f14a7f3a7f2a,0xf9a7f8a7f7a7f6a7,0x228dca7f6ba7faa7,0x126163214611a21a,0xfda7f2387f1b928d,0xb7f210b7ffa7fea7,0x4b7f63b7f22b7f61,0x216b7f5b7f2387f1,0xf9b7f18b7f27b7f6,0xfdb7fcb7fbb7fab7,0xf1c7f0c7ffb7feb7,0x7f2424c7f3c7f2c7,0x7f2127c7f66c7f5c,0xf892696c1f9c7f8c,0x5ac7f2da7fc92b87,0x92620643f20bc7f2,0xa7f646dc7f2cc7fc,0x25a267252ac7f5ae,0xfc7fec7f25262626,0x2d7f1d7f2120d7f6,0x42fa7fa92428933f,0x2a95a24d7f73d7f2,0x7f2645d7f25aa926,0x50b7fc87f67d7f6d,0x1268d7f26263d7f2,0xd7f2ad7f129d7f12,0x12d87f12121cd7fb,0xf121ed7fdd7f2492,0x611e7f0e7f212fd7,0x121626214921e87f,0xe7f63e7f2e7f2b26,0xed5f265e7f212124,0xb7f19f87f687f00d,0xf247d07e7f6e7f21,0x9e7f28e7f0a209c3,0xf67bc7f2b7f097f6,0x8d37e7f6e7f67dd7,0xf6299625a6241d60,0xf8e1f993cbe7fae7,0x5f2f5f99ac3f76b2,0x6093161d66c6f33f,0x7343134313997961,0x34973de7f4753435,0xe7f08d2b39174931,0xb2130930931fe7fe,0x122f7f61f7f0f7f3,0x3dd6f264f7f3f7f2,0xd323b7f592197f32,0x9bc3f6f7f5f7f208,0x1d68f7f27f7f5925,0x621af7f269f7f5ac,0x7f604b7f297f613c,0x7f647d06d9ed7f4d,0xf7fbf7f6d96f7f5f,0x164046171d0d909c,0xf7f040294df7f050,0x7d049ff7fd94905e,0xf609009008f613b4,0xd9cc3f7b2f061a57,0x90196067e6f795f0,0x8f60108fd90619d,0xd96408f308fd902,0x8f608f008f6508f,0x8f16321397f808f7,0x6146091832a08f90,0x1c08f65ab08f65a5,0x165ad08f1616357d,0x18f018ff08f6e08f,0xf64318f24218f611,0x718f618f518f2418,0x216324252146818f,0x191678914626918f,0x61b18f6464a18f63,0x8fd18fc18f615a62,0x5a028f64f18f64e1,0x28f228f6128f1612,0x428f616301040143,0x21616367d1646914,0xf628f61528f615a6,0x1a2ca7f61828f728,0x12126163214611a2,0x5a28f928f252f97f,0xfc28fb28f2121072,0x38f24f28fe28fd28,0x38f238f21138f240,0xf721421538f438f3,0xf4269638f2121108,0x38f2529b7f1920a7,0x12072522925838f7,0x8f21620743f2938f,0xb38fa38f25a219d0,0x4a97fe93d38fc38f,0xa5cc7fab7fe95b7f,0xe38f5a2030cb7cb5,0x48f5a9e1ff38f06,0x9616103015a1148f,0xe9212248fc38f5ae,0x48f2526448f348f2,0xa216748f1648f255,0xbb7ff921a7f32325,0x920843f203229252,0x48f65a948f848f2f,0x6c48f15ab48f25aa,0xf25ad48f65a215a1,0x96b7f4b97f198e48,0xb78b58d7f5acb7f1,0xf5a0805aae1f0708,0xaf48f848f5a19918,0x2a7f428158f058f3,0x252421252db7fc92,0x7f12120de7f25229,0x61620943f6c7f25c,0x248f358f258f2c92,0x325a5eb7f646458f,0x58f262625a2558f6,0x3a7f6858f758f266,0xf48f26322925fb7f,0xec7f212525a12426,0xa58f958f21a6fc7f,0x72525a0c7fa92428,0x5aa9262a95a2208f,0x24924a7f121b58f2,0x12107249d58fc58f,0x8f121f58fe58f212,0x68f249168f249206,0x121468f368f21212,0x1308f32492125a7f,0x6a7f1212568f1212,0x7f21408f39249212,0x21768f668f21219d,0xa68f968f21868f21,670028344754017]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := az stop_W 61 [0x1019843492510198,0x932510197094325,0x198843251019598,0x832510198743251,0x32510875d43254a1,0xd4325108a875d42a,0x875d4325100a875,0x5105a875d4325c91,0x643257e10675d432,0x349251084321067e,0x775d4325108875d4,0x413f743910f2510,0x9843251019743251,0x108984325a10f108,0x55cd108984329ed5,0x984338d510897432,0xa510897432da5108,0x1089843da510643d,0x846c32510746c325,0x251074381d251089,0x4325161d8974381d,0xd8984322c510898,0xc32510898432510f,0x898432510ec89848,0xf2d10898432510fc,0x432510c1d8984325,0x1089843254a10898,0x325108a89842a325,0x8984325100a8984,0x25105a8984325c91,0x898432ab51089843,0xca510898432510aa,0x9743492510898432,0x2510889809325108,0xcd10632510889743,0x107432107cd64326,0x4a0d251064a0d325,0x25107c64325107c7,0x1d843254a1061d84,0x61d8a842a325106,0x3251061d0a843251,4]
theorem stop_l_8_7 : ae true stop_T 8 stop_d_8_7 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1690 [0xb21c7f1928a7f323,0x8f02ee7f3212b213,0xf22e7f131dc3f250,0xe1d26219216203e7,0xc7f9a7f6d68fc68f,0x397d77d671b67692,0xf458f609e68f630d,0x62996868f5a62b58,0xd68f6c68f161f68f,0x7fc97f6092a5d95d,0xffa5d7f6fadc7f7b,0xd9e7f8e7f6996fd7,0x8f008f8f7f7f7f87,0x3f8b2fbe1f378f27,0x5f5f4f5f99ec3fa4,0x969916169e6f8e6f,0xf28f616169969969,0x8f348fd38f638f99,0xf578f6478f058f94,0x78f678f568f99068,0xde1d95d1878f9967,0xf26a78f5a978f6a5,0x3c7faa7f3c621b78,0x18d3610d0689b080,0xb21212b2c78f6d96,0x8f2161f7f0f7f213,0x2ba7f32326e78fd7,0x8f2fe7f324c7f59,0xd75d259fc3f808f6,0xfa5d95d259628f85,0xf5920d212165dc78,0x2288f188f088ff78,0x5d259488f388f259,0x7f2c85d75d3ca5d9,0x2da28b7f59d97fa8,0x7fbe7fae7f20d2da,0xb2f259708fcf7fbf,0xf6f5f0d3fb43f599,0x8fc18f592218fae6,0x59259158f448f242,0x4a56904a1019690,0x6904a290569588f,0xe9688f3940580e93,0x788f0f95390f9340,0x819392905690f93,0x8988f03a4888f809,0x8c9808084058019,0xa9808290569a88f8,0x83a98a98b88f6938,0x88f15187c88f8485,0x9f88f1291e88f09d,0x8fd88f01930098f0,0x298f8359198f39f8,0x9359498f39398f03,0xc098f397e88f3205,0xc88f304050405012,0x50130939a3098a01,0x18a0099a31504040,0xb928d10930931730,0x2c1d63b21525a521,0x5a25a2109141d62b,0x431096e1d23c6212,0x6913163598f13189,0x809a9485a8313138,0x8898f7798f698f85,0x938138a969869869,0x98982998f836983a,0x98fa98f80985848c,0x12086918690c98fb,0x1d98f8383698c938,0x491a98f698f09109,0x691091f98fe98f09,0x91091810a8f09183,0x3981813913981813,0x98f091598fd77f09,0x2a8f1a8f091b98f7,0x40d11d3f8ab2f691,0x38109109638f5f18,0x1093983698091381,0xfbb2fce1f13a8f09,0x6f19f5f492d3fc43,0xa8f4a8f109d77fbe,0x8f097a8f6a8f1495,0xba8faa8f9a8f498a,0x49ea8f09da8fca8f,0x73e77f0b8f09fa8f,0x91a8fe98f39c98f,0xaf5f3d3fcb2f81d3,0x1b8f369835931e4d,0x592c313092b8f398,0xf594d3f7db2fde1f,0x8f59ad6f3cf5fbf5,0x93e77f592b391d3b,0x315b8f4b8f359375,0x57b8f6b8f7343134,0x299b8f4753438b8f,0x917493134973ab8f,0xf39a3098a3093093,0x8ff98f390898ff77,0x3feb2f09309d1d2a,0x69303df5f1300d5d,0x2f0193092c313983,0x31d013b00a6d3ffb,0x3f77fce6f2c5f01,0xb8f34013430a0193,0x4050db8f390cb8fb,0x8f3fb8feb8f04050,0x93910493134900c,0x1c8f3101a47f38a0,0x911c8f3092c8f39a,0x9832109109a08f10,0x8434309358481463,0x3138634a8f813c8f,0x5c8f3438094c8f31,0x35a8f13153464309,0x4631316c8f609316,0x4b8f6a8f39189731,0x17c8f6434309bb8f,0x343098c8f3983693,0x8f13104643099c8f,0x16986cb8f5b8f37a,0x31bc8f6093ac8f13,0x698638a8f1312461,0x9cc8f85812316131,0x9818107049818580,0x84ec8fdc8f809836,0x849818124809fc8f,0x80980d8f381db8f7,0x41922d8f81811d8f,0x3569093d8f695319,0xa8f269db69229695,0x43f694d8f1690709,0x40d169319313120d,0x4a6935d8f6909698,0x1d858435a36d8f69,0x9eb8f6b8faa8f39a,0x8fee1f7d8f843430,0x9d8f35383830318d,0xf394c35329325309,0xf6939693ad8f1ba8,0x9bd8f8439830e43,0x4d8485819485a848,0xb8f087b8f7ca8f8f,0x809869813cd8f18f,0x83819380fe1fdd8f,0x85b88f8c9482ed8f,0x90ab8fda8f85c809,0x698c938120869186,0x482a88ffd8f86983,0x7ea8f805d84858a9,0x6938693169180c8f,81320946124950168,0x40d091e8f3940d07,0xd698691213940d1,0x93912e8f3909394,0xd12732493093e8f3,0xe8f3093969831340,0x8139498181391314,0x98a320b323913981,0xd3f0c2f498ffa8f3,0x2c398369303100d7,0x12c8f09fa3c09309,0x5f998d3f81c2f696,0x91096de6f3ff5fef,0x8369809139938690,0x98f32c0910910939,0xd10b8f399a327321,0x96e8f6935e8f83e4,0x985d75d9d3f2c2f3,0xf309390e8ffd8f35,0xe1d85d75d8e8f7e8,0xf39dad98f3998fda,0x591c8fc7d3a8f0a8,0xfbe8fae8f3139e8f,0xf59093959de8fce8,0xfad3ff43f3c2f0f1,0xc8f3593593593006,0x1ed8f6d8f2d8f39e,0xf0f8ffe8fee8f129,0xf8f3f8f2f8f151f8,0x8f7f8f6f8f05f8f4,0x73040504059f8f8f,0xf8fbf8f55daf8f31,0xf8f12b30900911dc,0x9f009fff8fef8fd,0xd6f409f309f209f1,0x4050509fbf8f55df,0x9009609f3b015040,0x9f709f0151dcd5f0,0x9fb09fa09f909f80,0xe09f609fd09f01c0,0x119f1019ff09f35d,0x519f419f319f219f,0xf619fdd5f35de09f,0x9f04a919f819f719,0x6f8f0250290501a1,0xe92020219202709f,0xc1809f7f8f0e9504,0x3e9c19f05ab19f08,0xd19f01260e98c0e9,0x8f025029f9202f95,0x9f08c20202909f8f,0x20f19f602103a4e1,0x9f8f03a50419029f,0x8c019805aa09f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := az stop_W 55 [0x61d84325c91061d8,0x1061dba8ea432510,0x43251061d5a84325,0x61d84349251061d8,0x1061d59809432510,0x743251061d884325,0x613f74513f32510,0x713f432510743251,0x3dd08432510813f7,0x32513dd084349251,0x8432513dd0598094,0x1034d7432513dd08,0x74322c4a1074325,0x20dd51074322cc91,0x510743251064d743,0x43251003d743286d,0x10aa8432ab2c5108,0x32ca2c51084322c5,0x51084322c510eb84,0x4322c5108434922c,0x884322c51059809,0x13f3251074322c51,0x107432a13f510749,0x287e5107b10f4325,0xd8434925104dd843,0x4dd598094325104d,0x325104dd88432510,0x2510743251029d74,0x7432566d107474d3,0x53ed10708d432510,0xa743210f0d0a7432,0x510f0d843210f0d5,0x32510f0daa8432ab,0xeb8432ca510f0d84,0x510f0d8432510f0d,0x9432510f0d843492,0xd88432510f0d5980,0xad325107432510f0,71]
theorem stop_l_8_8 : ae true stop_T 8 stop_d_8_8 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1236 [0xf02502905c9290c9,0x2129f0c92619f109,0x9f325246020202c9,0x2658f719fb09f620,0x296026558f2628c,0x12606819f309f025,0x9f2229fa92a98c52,0xf2409f72524a9032,0x1928c62a9919fc09,77071448547453170,0x9f00a2d09faf8f3b,0xfe8f762020219242,0x9f655d3993f8f696,0x8c60978f3ce09f60,0xe68f626099529f62,0xf8f0621729f629f0,0x635dbf8f0d94f8f0,0x9f592592b51d2120,0x25926a29f929f282,0x9f2cf8f35f8f1f8f,0x4120259e1d019ff0,0x941414094b29f31,0x41790790141c29f4,0xf4141e29fd29f091,0x192692141039ff29,0x2190320400a4012,0x3416979399399202,0x9139f69279469994,0x40d940401026909,0x59201a0d901a0d95,0x5927925242594242,0xf239f1b927927932,0xee6f439f339f6106,0x9f609609b08f539f,0x839f739f29129163,0x451f6ca39f6939f1,0xf194a739f29b39f5,0x9f5452956c4a3d08,0x3897e39fd39f29c3,0xf29f39f5551fbc37,0x295bc63406fc9839,0x89309149f29049f5,0xf2919349f249f383,0x4a449f01106f01f1,0x903e08f0f6f506f0,0x49f344934a49029b,0x3749f649f7090095,0x949f849ff9ee6f37,0x497f9493d39f29b9,0xb49f309309a49f34,0x6ff92f1f29651fb9,0x8ff91f6f3706f60,0x149fd39f29b9f93f,0x61b08f63f1f29639,0x18f63806fc9c49f,0x493c949229b94c8f,0x49fa49fd49f549f3,0x9f3059ff49f8324e,0x359f09ea09259f15,0x9498ea0950929b9,0x29751fb9559f459f,0x118f63906fea4f1f,0x909409e39f29b909,0x97891759f09659f3,0x97274859f7474978,0x4935747189738973,0x9137913959f74343,0xa59f848498891314,0x49f8398749f14984,0x58468898389659ff,0x8913b59f84343093,0xb5f1f0809059f38,0xb30b31357d0939f,0x34549f3393230b53,0xf87963838934c59f,0xf309159f37475249,0x31e59f7430934d59,0xf59f843430935846,0x743069f138190863,0xf3169f7434a49f35,0x8f59a39f76f1f851,0x259f37349f379321,0x309269f31291759f,0x469f01291369f309,0x70701569f7090097,0x9f769f669f091291,0x969f8469f2129186,0x69f821a69f8369f2,0x69f190a319c69f2b,0xb1901923469f191d,0x69f80979978780a0,0x779e69f1a990971b,0x9079f8187871f69f,0xa1981a1985848d90,0x9369f179f7178781,0x669f375919757475,0x6f01b98759c69f27,0xf6379f3f6f279fb0,0x151479f609609418,0x779f601679f579f5,0x6fc06f0e9053f5b9,0x18f13f6f01879f4f,0x9f979f979f5b9035,0x31349c79fb79f7a7,0xe79fd79f34391049,0x19089f309009f79f,0x153f51189f01b06f,0x3618f5f6fd06f03a,0x9f344933a4905b90,0x9f05389f30900928,0x33a3689f0589f348,0x82253f56889f789f,0x89f09718f63e06f6,0x3909509a89f5b919,0x6c89fb89f0910949,0x353f51d89f61418f,0x6c8f818f63f06fa9,0x289f3493a94925b9,0x9325f89f089fe89f,0x9f199f45099f432a,0x3aa89f979f579f29,0x399f03033a3918f0,0x9f5599f499f433a3,0x16fa9409a79f467,0x9f0489032a932463,0x489fb79f02490469,0x799f342020208902,0x2189132524214349,0x12791589fc79f349,0x49214924899f2489,0x2399f8912689f392,0x64309999f3421203,0x4230232632632524,0xfd79f289f34a99f0,0x9632340503030789,0xb99f6fa093431b76,0xc99f3243fa69fa79,0x464009d99f043131,0x3430639b80621050,0x3f99f134089fe99f,0xf3279779f5932524,0xda7932792889fe79,0x534351a9f0a9f713,0x9f3a9f31732a9f47,0x6a9f3093095a9f4a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := az stop_W 60 [0x32510743251005d7,0x743251016d797e4,0x2541d0748c32541d,0x43254a141d08ac43,0x8a842a325141d08,0x141d00a84325141d,0x4325c9141d084325,0xba8ea4325141d08,0x141d05a84325141d,0x434925141d084325,0x598094325141d08,0x5141d0884325141d,0x843254a10a6d8432,0xa6d8432510a6d8a,0x510a6dba84325c91,0x843492510a6d8432,0x6d59809432510a6d,0x2510a6d88432510a,0x8cd7a7e432510743,0x8c32552d07432510,0xd0843254a152d084,0x52d08a842a325152,0x325152d00a843251,0xd084325c9152d084,0x52d0ba8ea4325152,0x325152d05a843251,0xd08434925152d084,0x52d0598094325152,0x4325152d08843251,0xf2d1084325109cd7,0x8c3254a10848c325,0x910848c325108a84,0xc32510ba848c325c,0xaa848c32ab510848,0x32ca510848c32510,0x848c32510eb848c,0xc32510848c349251,0x848c325105980948,0xd32510748c325108,0x1d64325108ad749a,0x643251e2d643251d,0x32bcd106432acd10,4]
theorem stop_l_8_9 : ae true stop_T 8 stop_d_8_9 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1250 [0x491504040507a9f1,0x9f090099a9f8a9f0,0xca9f07a9f1ba9faa,0x1491fa9fea9fda9f,0xb9f2b9f1b9f0b9f0,0x94095094b9f83213,0x9f6b9f5b9f094914,0x1524242528b9f17b,0x6a9f29b9f1a8a9f2,0xbb9f28b9f1ab9f1a,0x9f21eb9fdb9fcb9f,0xb97a9f120c9f1afb,0x919c49c178978971,0x42b98b9f11c9fb93,0xc9fb9391b91ac182,0x522925213c9f24a2,0xb9242ca9f0a9f192,0x219219244921274a,0x4c9f0e94e90304e9,0x41928e947bb9f3e9,0x21a42e9cbe935c9f,0x2f9242f956c9f2f9,0x39892da9f021a9f3,0x147c9f193a232192,0xc9f1a428b1414b94,0x1945194199c9f248,0xc9f4194873acb9f8,0x21bc9f2c93a8b19a,0xb9f202a9f2522925,0x2c989c9b924db9f4,0x9f2c95c9f219cc9f,0x9f2412ea9f321adc,0x12492324243924ec,0x212ea5fc9f2ea242,0x920321a190d9f249,0x3ac9f21a89eb9f20,0xb94141d9f2a921a2,0x2524a92192d9f214,0x92792427a92fa9f7,0xf8a9f1913d9f2121,0xfb9f5b9f20b9f3a9,0x1949212390ab920a,0x3993697992192192,0xf1a99091a11a1b9f,0xc9f99b91a39374d9,0x19991b1a342421ad,0xd9095d9f1911921a,0x196d9f4192d9b919,0x93081a29bd97d9f2,0x1a381980c9f1a091,0x216a9f8d9f259219,0x949ad9f9d9f259b9,0x9f24a9f325929925,0x21923239593b9f2b,0x4a44a2792544a44a,0x932f94f943792427,0x254c94c9243f932f,0x792c94c94c9202c9,0x63264ea47923bd9f,0x430a420a32339632,0xb7963230a430a313,0xb799943991b99431,0x343134643d943131,0x33963d98621cd9f2,0x9f24213435943594,0x97913235932593dd,0x91490914095ed9f0,0x425319a09b9fd9f0,0xb939a30934315243,0x9f311e9f0e9f2791,0x14e9fb91413e9f2e,0x29042904a317307,0x79104ab9796904a5,0x9305e9f3e9407930,0x3f90f93f9179403e,0xa1014b9414504030,0xe9f7e9f196e9f303,0x79079079803a5048,0x9502905019e9f0c9,0xc90e9f20ed9f80c,0x1316d41a03040c91,72927119573688116,0xce9f3ea10ea5be9f,0xe9f3093ea01ade9f,0x14a94ee9f79a9301,0x9824a9534a9079a9,0xf3400ab900a01937,0x930300ab92e9ffd9,0xf39979fe9f399379,0x3d940b90103990f9,0xd912f9f1f9f013b9,0x903e9f3093d90193,0x15f9f4f9f3f9f795,0x1b93793592759359,0x9609a18f61564519,0x9f4199b6f16f9f60,0x9f9f6191468f9f7f,0x27389af9f7457891,0xc7319bf9f7791948,0x4cf9f17197278976,0x7f9f789031341713,0x9f18903929757970,0x38908908f9f489df,0xc894ef9f89454019,0x4538962827c9894b,0x94329454389ff9f6,0x1714313917199c13,0x919c1319c7799c13,0xc00af399c4849398,0x20af10af38963919,0x9389130af6434309,0x40af391930731931,0xaf3150af7431376,0x8934643134313096,0x30339680af3970af,0xf747134390af1398,0xf951f31343431a0a,0xc18f5939f9f675c2,0x26c0afb0af397939,0x18f190abd3f46c2f,0xc8fd18f61d0af61a,0x9392453452432b98,0x93138a212493134,0xd9094b0af60af313,0x50929409b9e0af09,0xb98a09109498d909,0x9cd3f47c2f69a51f,0x81c9fb9e18f0919d,0xaf1c0af09398319,0x1af21af11af01aff,0x1af61af51af41af3,0x1afa1af91af81af7,0x1afe1afd1afc1afb,0x2af22af12af02aff,0x12962af52af42af3,0xa2af92af82af72af,0xafd2afc2afb2af15,226]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := az stop_W 62 [0x25107d10f4325107,0x43250ec22d7461e3,0x22d843254a1022d8,0x108a22d842a32510,0x4325100a22d84325,0x22d84325c91022d8,0x1022dba8ea432510,0x4325105a22d84325,0x22d84349251022d8,0x1022d59809432510,0x7432510822d84325,0x5153d0643251011e,0xd10719d432510743,0x25f2d10ec8432537,0x8a843254a10ec843,0x5c910ec8432510ec,0xc8432510ecba8432,0x10ecaa8432ab510e,0x8432ca510ec84325,0x510ec8432510eceb,0x9432510ec843492,0xec88432510ec598,0x7471e32510743251,0x25d2d0743251081e,0x43254a1d2d08ac43,0x8a842a3251d2d08,0x1d2d00a843251d2d,0x4325c91d2d084325,0xba8ea43251d2d08,0x1d2d05a843251d2d,0x4349251d2d084325,0x5980943251d2d08,0x51d2d08843251d2d,0x108432510d5d7432,0x254a108ac4325f2d,0x8ac4325108a8ac43,0xab5108ac4325c910,0xac432510aa8ac432,0xd5106ac432ca5108,0x8ac4349251084383,0xdd25107ac4325108,0x10643251071d7431,0x432c7e106432b7e]
theorem stop_l_8_10 : ae true stop_T 8 stop_d_8_10 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1321 [0xf2af091409583691,0x35203af321b9098a,0x93b938a31242534,0x9fb9123af13af343,0x301333af1b91414e,0x974b1aff0af19397,0x93731974a2697572,0x3417574c1af01afe,0x931397b90e93e935,0x5729d1af11aff942,0x937f93713b93f939,0x574e1af21afbf9f1,0x1943af371903af87,0x9719737963af53af,0xc973af8f1af31afc,0xc92824c9b5d29c95,0x1a7373719319c930,0xa413957402af41af,0x3af3b5d737383af1,0x3afa3af39b5dea59,0xb5d2912af51af1ab,0x941c3af74373ea39,0x928757422af61afa,0xaf71af1937a9c97a,0x39b2af2372af0b32,0x39193731900a80af,0xf82af742af81af99,0x39943113af309c2a,0x1d3af7b9399399b9,0xb5d3e3af71940af3,0x52af91af1939f3af,0x3d939d2af0392af8,0xafa1af594359b931,0xf2af3e2afa2af762,0x4af713b935923af,0x50450b93759314af,0x24af609609028f61,0x934af601460905f1,0x1dd3f49c2f9f1f14,0xac8f128f6f6f116f,0x4af444af33afb949,0x4af84af74af64af5,0xac2f696b4afa4af9,0x28f63216f99ed3f4,0xf83698b91c4af092,0x1094939409509d4a,0x8f6b99a091e4af09,0xf4bc2f21f4af6102,0xf328f63316f59fd3,0x35949253452b9bc8,0x4324139a30931349,0x5af259315af05af2,0x5445af04035af32,0xaf30104128049101,0x5029054104198955,0x419269044af89db0,0x5e9f897930897910,0x354af894c403890,0x2905465af040379,0xd4af8064af895c05,0x30408904005af20,0xd80638964575af04,0x15af609374af8926,82067861699303728,0x890185af30891914,0x1313491318913891,0x914989495af89489,0x1038918912821498,0x64309a5af3489189,0x31896c5afb5af389,0xaf208a0191363491,0xfe4af30a40104084,0x9630a3031341925a,0x63f9f394af1b36b7,0x1043131d5af38979,0x1e5af04013464010,0x93a4af9b0bb06389,0xf5af1fe9f335af60,0xaf59389106af7943,0xc2f3b4af239a7934,0x71359303428f679c,0xf317316af4753435,0x3093093b936af26a,0x934015040405014,0xf3146af301b93090,0x76af0914166af56a,0x52186af24a091832,0x2324219219252292,0x43296af3413e94e9,0x32f95a6af3f93e93,0xa4b6af193a3232f9,0xd6af24c6af342143,0xc932194193a53419,0x2016af2522924292,0x6af2321932c9b923,0x63234632f6af326e,0x214b941452a93232,0x46af792524a92193,0x3400ab9312192324,0x96320ab956af26af,0x32e6af07af399376,0x427af639917af324,0x8062147af2337af,0x3b935943b93593d9,0xf3259367af57af21,0x77af1b93266af36a,0xaf6416f87af15645,0x91b7af7f6fa7af97,0x6e7afd7af4c7af10,0x8389108af6f7af14,0xf417401ac18af845,0xc7af469179169b51,0xaf79456948969890,0x79db38af896c6928,0x8af34538948af169,0x4320d7af469c51f5,0x434c68af89294569,0xe7af4691869d51f,0x8096978af8389889,0x198af807985c88af,0xa8af39ac47493989,0xb8af3093891391ac,0x93ac1c8af3434349,0x9139891ac131ac18,0x4ec2fbf1f1391ac3,0x9f6f1716f4910e3f,0x438af49b9109528f,0x8af4940988af68af,0xfc2fe51f3e8af09d,0x3203f7af167d1e3f,0x8ad8af390b304369,0xaf794309af1f8af3,0xd2ff51f329af3919,0x325908af3628f790,0x2f01939ae8af3979,0xf01416f00a2e3f1d,0x28faf6f816f0139a,0x4504504040b9037,0x1049313490430404,0xf30939a3098a0439,0x3b959af49af597f6,0x3579af742969af45,0x8a3099a344975949,0xf72d2fcf1f061fb9,0x6f3a16f916f593e3,0xc9fb9593828f59bf,0x309397398af47472,0x5199af0989af1291,0xb9af09a9af1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := az stop_W 58 [0x251074e10f325107,0x3250fc85d743f10f,0x5d843254a1085d84,0x8a85d842a325108,0x325100a85d843251,0x5d84325c91085d84,0x51085d84325105a8,0x432510885d843492,0x32510743251039d7,0xc84325179d07456d,0xa10fc84325f2d10f,0x432510fc8a843254,0xfcba84325c910fc8,0x32ab510fc8432510,0xfc8432510fcaa84,0x2510fceb8432ca51,0xfc843492510fc843,0x510fc59809432510,0x3f7432510fc88432,0x9d325107432510b1,0x5107432510a7d744,0x43251018d74ed432,0xd108434925f2d108,0xf2d10598094325f2,0x74325f2d10884325,0xd325107432510b7d,0x107432f5d5107473,0x32a5d5107ccd4325,0x1d843492510c1d84,0xc1d59809432510c,0x432510c1d8843251,0x32510743251004d7,0x743251072d75ed4,0x4324a10742a324a1,0xaa8432ab54a108ea,0xca54a10843254a10,0x843254a10eb8432,0x254a1084349254a1,0x843254a105980943,18024276232]
theorem stop_l_8_11 : ae true stop_T 8 stop_d_8_11 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1558 [0x173c9af475343571,0x405019a3098a3093,0x98a01d9af304050,0x4176afb9130939a3,0xf194a39832131b91,0x4a56929695191e9a,0x6936944a1694a419,0xe9f9af34139584e9,0x9f95310aaf313834,0x343f93969f939532,0x19858419411aaf84,0x43a2aaf809198194,0x40c9af8582984c93,0xaf3aaf86983198c9,0xa9d9af798584a978,0x9af0b19694a96938,0x30a29af39a9af238,0x9af759f8af394319,0xaaf435939b9af239,0xaaf359395aaf6934,0xd16f1a156451ab93,0x7aaf6df6f1a6aaf6,0xaf9aaf48aafca7f1,0xfcaaf1abaaf146aa,0x6f994e3f74d2fef1,0xaaf1aef6f3f16fe1,0x457b91a99df6f31d,0x493134973eaaf453,0x310baffaaf343917,0xaf01d16f01309309,0xd95e3f5d2f0d91b,0x450b91aff6f026f,0x93104493d94905,0x3043079040b91309,0xbaf3baf3d932baf0,0x241072545baf2414,0xbaf248aaf026baf3,0x2791279252292547,0x3458baf343792424,0x3899aaf03899baf1,0x254124aaaf023242,0xabaf120eaaf25229,0x7923bbaf79241242,0x91323632632f6af6,0x119724924cbaf248,0x349dbaf342321212,0x1891fbafebaf3214,0x3924921891313492,0xcaf321214212baf,0xbaaf026326321212,0xaffaaf3134313423,0x3231343136e3f23b,0x3279627af31a7796,0x234607af31311caf,0x9631a83086212caf,0x33caf1343131343d,0xaaf5934caf242134,0x7924baf0baf3279c,0xf5caf226f7153232,0x97090a28f6caf107,0xe9780151517caf00,0x207f326f049453f5,0x3b28f1107f018caf,0x495340134313e950,0x9bcafacaf9caf3,0xaf03a226fccaf709,0xaf84953a404191dc,0xf519fcaf809009ec,0x8f307f426f049553,0x956baf8193a508c2,0x3f561daf780daf04,0x9d28f63526f5b65,0x4954091349512daf,0xf25daf4daf3daf09,0x469126daf69a9a28,0x7dafecaf7495a942,0x753f5a958dafccaf,0xf8e28f2a97626fa9,0x528255af7a952dc8,0x9302adaf89daf249,0xcaf05bdaf0521401,0xaf3daf20daf9cafe,0x726f76967692709d,0x7137690cdaf8f28f,0x1bddaf7fa0975874,0x9edaf05014028017,0x808070850290500,0x14fdaf120adaf809,0x22925ccaf0eaf252,0xaf727ec8f2727275,0xf1eaf142021dafac,0x7f3eaf2eaf7ca26,0xf09138f5eaf4eaf5,0x12912917eaf7c6ea,0xbeafaeaf9eaf8eaf,0x6fb26ff9ff1f29f9,0xeafceaff9607f3c2,0x4f93238ff9507f3d,0x49293413413434f9,0x3090faffeafeeaf3,829656986743561,0x26f04a2faf01a26f,0x1040d8f338f707fd,0x94194194744a4174,0xf70900973faf0492,0x6faf05faf70494fa,0x63e26fea102f2967,0x93ea417faf09438f,0xfaf0949294091340,0x2f29c9afaf9faf8,0xfc9bfaf818138f22,0xd8f8538f2807ff26,0x24c94c9418412421,0xfaf83faf24929484,0xf8249dfaf81faf2c,0xa328eaf0ffaf2efa,0x33faf2400bf2420,0x727821410bf120b2,0x5fafeeaf7799eaf6,0xbf71b0974efaf809,0xf8638f036f302f20,0x48287171b779130b,0x450bf18480940bf8,0x938aeaf082858481,0x2f86faf08feaf38d,0xbf2427907f136f40,0x47970bf1241faf60,0xaf2779beaf592752,0x75272d8f27ffaf8f,0x49751b3d51047401,0xf72901010404904a,0x580bf19097090838,0x8ff57fd25f04ab3d,0x9194ab39f54d8f93,0xf7a0bf90bf579197,0x53f567070c0bfb0b,0x9a38f63236f6729,0x395409137251d0bf,0xa0929e0bf0910949,0xbf6912169838f259,0x1bf51694246912f0,0x974249212124920,0x61f793a0f52979a2,0x7f7336f272a53f52,0xf525d8f69b38f206,0x11bf526927972c39,0x1bf69721bf2701bf,0xf07034f90bf51923,0x2937193c38f2941b,0x1bf551bf2954536c,0x93539780f7780f71,0xf5361f34a0f61bf2,0x2167f3436f272a0b,0x6c2937252971bf23,0x93981bf2901bf545,0x2db40db019591bf2,0xf020202750292049,0x78972727f4d89a1b,0xb53f2b0bf120272,0x25c1bf2589dbb1bf,0xbf72392522928249,0x1bf02db2e1bf02d1,0x72520902bf2589f,0x2328c53f89c0bf12,0xe0bf20b502905219,0x76927020502921bf,0xbf69d38f536f7696,0x2bf70937fa779012,0xdb32bf7fa293fa2,0x2905040290519269,0x90909b8019727050,0x942bf02083031bf6,0xf272727522952bf7,0xda37da2da27796d8,39]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := az stop_W 57 [0x32c91074325105b7,0xa842a32ab510842a,0x2ca510842a32510a,0x842a32510eb842a3,0x32510842a3492510,0x42a325105980942a,0x32510742a3251088,0xd7432510dcd742ed,0xd432510743251050,0xa8a7487d325107e8,0x432105a8a7432100,0xaa8a8432ab5108a8,0x32ca5108a8432510,0x8a84325108aeb84,0x4325108a84349251,0x8a84325108a59809,0x3251080d74325108,0x325106cb43251074,0xa51064327a5107cb,0xa8432100aba7327,0x5100aaa8432ab510,0xb8432ca5100a8432,0x25100a84325100ae,0x8094325100a84349,0x100a884325100a59,0x7432510a1d74325,0x251051d7484d3251,0x9108ea432c910743,0x25c910aa8432ab5c,0xeb8432ca5c910843,0x925c91084325c910,0x7094325c9108434,0x5c91059809325c91,0x874325c91088432,0x43251011d7325c91,0x10aa8ea432ab5108,0xa432ca5108ea4325,14]
theorem stop_l_8_12 : ae true stop_T 8 stop_d_8_12 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1873 [0x2bfe94b962bf4104,0xbfe949029103d017,0x38f0105050104982,0xbfa2bf0900992bfe,0x34fe92903d04e9b2,0x8feb6f596f02b4f1,0x94c19f8d8f148f04,0x1bf294e94e90e94e,0xe2bfd2bfe90c2bf4,0xa0f13bf03bf0f2bf,0xbf08234f23bf5036,0x85c9f503248f29c2,0x3bf2933bf53bc293,0x92963bf53bf35394,0xf0394c7070707040,0x2f3a1d57574373b,0xb397913d2bfe9076,0xcb808cb8702f310c,0x9818cb38e918e2bf,0xf394848493983988,0x393bf039a1dcb83b,0x309b3bfa3bf39584,0xf2bf802fc3bf8434,0xf3900b5030383231,0x3bf736f7902fd3b,0xbf8790e3bf3348f6,0xbf3a1df3bf747553,0x430435343530904,0x4bf03903014bf395,0x2f05343435757432,0x48f5913bf267f7a0,0x4bf34bf63bf39734,0x8229b02f037a0f4,0x24032154bf01e38f,0x1349392934134138,0x350090508a210493,0xbf09109434bf04bf,0x9091095092913464,0xc02f29648a095094,0xbf29381a4608334f,0x544bf09390940961,0x51c3d51074bf40f9,0x29010490f94984bf,0xf090648f94bf1040,0x1f911ff9b4bf0a4b,0xb6f696f0f9c3d5c2,0xcf9ff95ad8f748fa,0xc4bf59baf48aff90,0xff4bfe4bff90d4bf,0x3f5625bf15bf005b,0x935bf63936f682e5,0x945bf54091382510,0x9492f80f09390950,0xf529098a55bf0910,0x392f53f5661f39a0,0x3648f2367f3a36f2,0x393252321265bf31,0x1349395343134313,0x3870f2870f212493,0xf75bf3430932938a,0x4c4bf551bf29585b,0x29595bf2945bf545,0x7434f19b5bfa5bf,0xf29539371903848f,0x95093454d4bf581b,0xf3aa0f5d5bfc5bf2,0x2467f3b36f272761,0x9039a1d890393723,0x189e4bf13434c398,0x3952293e5bf03492,0xf2589f4bf1398972,0xf2394924c4925f5b,0x6bf3989390390063,0x3530926bf3516bf0,0x5bf1395229336bf0,0xbf23039163f23890,0xbf63902905030314,0xa43575bf30977915,0x3948fc36f769293f,0x7293fa7fa79046bf,0x2930d3bf34c56bf,0xa293539039030395,0xbf397925bf59343d,0x5229366bf085bf55,73247557046970151,0x903a4976bf29113d,0x48f86bf501010504,0x29a6bf1996bf090b,0x8f567fc35f03a13d,0x193a099f29cd8fc4,0xa0b6bf95bf294194,0xbf0e6bfd6bfc6bf3,0x34fe02f29607bff6,0xf09d48f63d36f685,0x6af381a4117bff19,0x7bf392940913409c,0xbf09109498c5d092,0xca0f49a09547bf37,0x5d634ff02f29961f,0x7f896fe36f5b4fc,0x467bf0957bf667fa,0x43af6e9f4c5d8c9f,0xc5d87bf2940977bf,0x7bfc5d09a7bf97bf,0xa61f4da0f47bf09b,0xbf818b48f2012f29,0xf996ff36f28212c7,0x888f8e48f767fb07,0x2199f29029f2dd8f,0x53af7e9f48241841,0xbf2942aaf84d6af2,0x92e7bfd7bfa5bfd7,0x89a20985249250d4,0xbf250df7bf828245,0xf28bf818bf250d08,0xb61f4ea0fd5d238b,0xbf68bf58bf112f29,0xb4f50d734f88bf78,0x67fc07fa96f046f6,0xa8bf498bf299f298,0x63af8e9f450d9c9f,0xdb8bfb5bfe7bf29,0xbfd5d28bfdac8bf5,0x295f8bf50de8bfd8,0x919bf5409bf543bf,0xe7bfd7bf295b6bf2,0xf48f08834f03fa0f,0xbf29bf3938ac9f03,0x497178bf4d01939,0x4019e8bf2087bf39,0x7db7078b78070750,0xf1759bf877949bf0,0x8bf2797bf3779c6b,0x1873793a707212ff,0xb469bf848189d6bf,0xb312ff7bf27bf828,0xb4819399f88b8088,0x488b870839858488,0x4889bf0848b79bf8,0x18a9bf0899bf7819,0x8bf80982813e6bf,0xb2390198383412f,0xbf2037bf30500b50,0x788b7030500b1918,0x8bf809779f6bf678,0x8f7146f512f52bf2,0x429bf8790b9bf805,0x40780f4dc9bf757,0x8198085041940505,0xf780801938bf8090,0x70757479d9bf022b,0x2747bf377907bf59,0x58f967f79612fd5d,0x1858739bf3ed8f1,0xc949851d3d510484,0xe07fe9bf346f0490,0x5c9290181048f9bf,0x7f08b4f934fc9d3d,0x39f5129f086c7f5c,0x5abaf8c90df9fc9f,0x801abf800abf23bf,0x1b0f4abf3abf2abf,0x46f07a34f363f503,0x1e07f015abff07f4,0x43137cc9f503258f,0x97abf6abf7534013,0xf8abf35810493134,0x6f043090093299ab,0x404191aabf010134,0x8101849033bf5119,0x809009babf840549,0x34f463f51929d8bf,0x8358f017f546f08b,0x819bd9f819049f50,0xbf0cabf33bf5bbaf,0xbbf0fabfeabf8da,0xbbf2bbf1bbfbabf8,0x63646f6820abf563,0xf5bc093825094bbf,0xf09395bbf0954cab,0x8907bbf6bbf09090,0x6abf0249058bbf05,0xbbf202050292dabf,0x89bbbf02020abbf9,0xbf12825249cbbf25,0x27abf3890563f21a,0x82827023fabfeabf,0x24925c425c898082,0x282828285229828,0x20ebbf205d89dbbf,0x319302828389828,0xabf0405029052c94,0xda2020502920bbf8,0x17f746f869686920,0x386908fbbf0458f1,0x8369848c9798e6af,0x1cbf809809690cbf,0x792b0f0e5d27805c,0x7c34f663f2abffa0,0xa073cbf217f846f0,0xbffa797dc9f249ff,0xf7470953bf4cbfba,0xc940e5dda6cbf5cb,0x80fa80850297cbf0,0x9428cbf020698083,0x252292da4229252c,0x8f0763f23abf5928,0x323aaf79235932fd,0xf233bbf1bbf29abf,0xbf020e5d272da6bb,0xacbfda29d5d2799c,0xda07903b0ffae5d7,0x49fda072863f4abf,0x763bf2bbfda79723,0xccbf64b9bcbf4124,0x4925b49229123d21,0x6317f2dcbf6946f2,0xb23d29612091ecbf,0x67f517fd46fc46f5,0x1a61a21a6242096c,0xb25b24bbf71bf296,0x2727272727272625,0x49fcbf3942424939,0x9752430dbf63912,0x2dbf24343491dbf3,0x2826828239232327,0x3926d398281828]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := az stop_W 56 [0x51088ea434925108,0x7434fe25107ea432,0x51014d743251025d,0x1074d3d325107432,0x32105aba74396d25,0xaba8432ab510ba84,0x2ca510ba8432510a,0xba743492510ba843,0x325108ba80932510,0x10d0d7325108ba74,0x7440d3251074325,0xab5105a84325d4d1,0xa84325105aaa8432,0x105aeb8432ca5105,0x8434925105a84325,0x5a598094325105a,0x74325105a8843251,0x325107432510b00f,0x8432510f4d7aad4,0x2ab510843492ab51,0x8432ab5105980943,0x510e0d7432ab5108,0x10727d4325107432,0x492510aa84a2d325,0x59809432510aa843,0x25108aa8432510aa,0x510743251037e743,0x43251065d7493d32,0xa510843492ca5108,0x32ca51059809432c,0xe3d7432ca510884,0x74e1d32510743251,0x2510eb84346d2510,0xb84325108eb84349,0x4925108434925106,0x49251092d84420f3,73826470909763]
theorem stop_l_8_13 : ae true stop_T 8 stop_d_8_13 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1830 [0x32342523232320b2,0xf3952434dbf63dbf,0x6bbf2323232725db,0x6f072812f2919da3,0x724032016dbf0194,0x9313490293413413,0x939a3098a0439104,0xdbf1317dbf317f30,0x91bf29134139dbf8,0x99a344921312493,0x2f29e61f35b0f8a3,0x32d67f3e46f27291,0x97bbf91bf2937242,0x3d51046401653093,0xf0490ea49adbf51e,0x6cdbf717fbdbf056,0x960eae3d5ea091,0xddbf09bf561a6ea5,0x60ea6fdbfedbfea0,0x7b0f2ebf1ebf0ebf,0xa6f07d34fa63f503,0x1717f013ebff67f6,0xe9f370d9f503758f,0xbf534013431a3afc,0x7880f74ebf19bf19,0x391049313490880f,0xf5199a3098a30935,0x1056f0390e34fb63,0xf077f7a6f015ebf0,0x3431319319503858,0x4905b3afde9f3401,0xf03980f301049313,0x29b7bf38a0539980,0x97ebf39a6ebf340,0xdbf55bbf2956ebf3,0xebf8ebf294ebf54d,0x938263156f682659,0x124905aebf058903,0xf390939089020492,0xf134935cebf35beb,0x52293debf0389edb,0xdbf123230c63f239,0x896828239560f89f,0x503035dbf230398,0xbf0ebffa3da39029,0x34fd63ffa629097e,0x1a796817f256f07f,0x9da0970929bffa37,0x3231ebf593dbf30,0xe63f23952293eebf,0xffebfda0939da323,0xf230fbf036ebf2eb,0x38b0f097da2941fb,0xda3727072f63fda0,0x33d29a94a94739bf,0x9492fbfa94969291,0x17f4fbf3fbf556f6,0x9169a956fbf5fbfa,0xf656fa933d29a956,0xfa969fc7fec7fb17,0x94a94a9499f29229,0xf8ebfc5bf294694a,0x9699fbf8fbfa97fb,0x3ab0fbfbf69afbfa,0xf7044fb12f29171f,0xfc17f856f756fcb4,0x17f31dfbfcfbf277,0x4329f3958f1efbfa,0xf729341341372d9f,0x49313497370f7370,0x3500cfffbf343917,0xf01556f195309309,0x7144fc12f29110c,0x1069a58fd17f956f,0x979719599f294174,0xf490d5bf2941941,0x5709009750449766,0x7660f79ebfd5bf29,0x30cf076920cf660f,0x21897fbf140cf707,0x272727492450cf24,0xf242727275242727,0x7970cfa92424960c,0x98fbf190cf80cf27,0x99fbf12727927277,0x392492125205d218,0x82828282828220cf,0xcfa925c828728524,0x16912b0cf72a94a0,0x2afbf02386932693,0xfbf32500b5242193,0xcfa920b230cf02f,0x2782325242a9423c,0x97cbf7fa87796967,0x9d0cf8b58fa56f76,0x8705de0cf709879a,0x8a94f0cfa90cbf82,0x386938690828584,0x42783e17fb56f869,0x47901cfa92425252,0xcf779bfbf592752,0x90e8f272da240cf0,0x1504040501492727,0x1cf19097090d58f7,0xf263917070f45f11,0x63c56f998e3f77d2,0x99272121cf09e58f,0x40959bbf09740913,0xa36b31cf09496b49,0xcf41cf59d58f2099,0x242525942461cf51,0xf259499a0979a524,0x97d56f599e3f78d2,0x92722e8f39f58f25,0xabbf27239285af75,0x81cf71cf3949bebf,0xf31cf28abb08a219,0x1b79d2f39492171c,0x91cf068f39e56f67,0x399a397897137990,0x1cfa1cf01939171b,0x19704920bb490bbb,0xc1cf181cf3909390,0x926be1cfd1cf2189,0x39272392727279a4,0xc02cf47c5f1cf149,0x7c268f12cf149157,0xc6f132cf7c22cf09,0x9bfe5bf73bfa1bf0,0xcfdebf0dbfbbbf4,0x2cf62cf52cf42cf7,0x6fd9be3f8bd2f267,0x2182cf09368f63f5,0x24091ebaf093d928,0x949409580cf0983,0xd2f20a09bb8a92cf,0xf498ace3f273f0ac,0xcf313268f20a3066,0x324e8f3468f212a2,0x3431343138a4920a,0x5259bf32fbafb8af,0x990cf1dbf2425343,0x2cfb2cf38a0938a4,0xf23bb2342cf0349c,0x952cf63232320de3,0xd2f6b9ab2cf30977,0x2cf568f3166f1b7d,0xcf138a3131b7791d,0x3903cf23f2cf73e2,0xe3fed2f308362cf0,0x36b39a3983266f0e,0x92cf397972cf5931,0xf23cf7913cf1c2cf,0x493732723492133c,0x6f39491584848581,0xf153cf027f43cf56,0x993918398b1bf9d7,0xb990f3f70e2f022f,0x127f3766f666f496,0x9027f373cf63cf99,0x136b4937993668f9,0x6bfd1bf73431343,0x6b496b4984753435,0x936b93cf83cf349,0x91a3cf0d9566f013,0x4950404050d94041,0x3f1e2f019bb09810,0x68f227f866f0491f,0xf00caf819d908087,0xb3cf3949816bfe1b,0x23903902f3f2c3cf,0x8a23913921932391,0x1b3cf83cf398a9a2,0x6f681b82e2f39492,0x8991d3cf868f3996,0x1b39bb39889811a3,0x3cf8189e3cf13918,0x2f39bb0986b04cff,0x81939a66f689b83e,0xf218914cf13981a3,0x929a4929a34cf24c,0x392392393f3f2394,0xcf93cf3923925932,0x54cf46544cf109c3,0x74cf6d66f64cf156,0x109194cf427f84cf,0x89bf36bf93bff1bf,0xf6a4cf1a0cf6dbbf,0x3f75e2f222f59b4c,0x27f3f66fe66f595f,0x427f3d4cfc4cf595,0xaf35937593968f59,0xf734313431b5af10,0xbf475343599bfa3b,0x199a8a30934973eb,0xd66f0496f3f6e2f0,0x627f076f01e4cf01,0x13430a019303a68f,0x5049c5af20af340,0xf3a9bfb3bf040504,0x939a38a098a49b0c,0xf3f239a23a4cf030,0x3b4cf5938a323137,0x5cf05cf23f4cf132,0x25cf193238f3f231,0x8f0145cf28a235cf,0x37d55cf199e5f250,0x55cf02020d210d02,0x1d3975cf65cf0301,0x85cf37d031390193,0x37d0a5cf95cf3903,0x404050104340133b,72216237255725904,80247938071665969,0xf495f00aaf3f8e2f,0x29f033e7f2e7f377,75421619398383924,0xcfc5cfb5cfc0cf39,10866581]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := az stop_W 62 [0xf0843492510520f8,0x9251084349251620,0x92510d5e84720f34,0x43492510820f8434,0x108434925920f108,0xb20f84a20f34925,0x2510c20f84349251,0x3492c13f51084349,0x9843492510300f84,0x2510597434925105,0x1088432510597449,0x7349251087434925,0x4349251084325108,0x5107093492510709,0x94325101a8094492,0x101ad84325101a70,0x3251d20f08094325,0x809432510d7e8094,0x7d809432528d10,0x432d951080943251,0x51060943d9510709,0x7094351030d743d9,0x3251088093251059,0x598094251087094,0x1031d59843251ecd,0x9843251031d74325,0xd05984325e20f105,0x23c51059843251ae,0xc1064323c1059743,0x74325fa105984323,0x32fa106432fa1059,0x107432d8d5105984,0x8094325107434925,0x5108597432510859,0x860d842510859732,0x3251e5d088432510,0x39884325108a1e84,0x8432510397432510,0x7d10884325108e1e,0x4325108b1e843256,0x8e7e843251f1e088,0x432e951088432510]
theorem stop_l_8_14 : ae true stop_T 8 stop_d_8_14 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 1811 [0x9f03be5cfd5cf219,0x285cf190a157f2d0,0xe9f56af342192020,0x4f5cf319321f5cf2,0xb193139193043193,0xa343916cf2306cf0,0x219391931926cf30,0x5af3baf3136cf28a,0x42193226cf34192,0x20546cf21bf20bbf,0x90446cf03020da20,0x6cf0503034230353,0x230cf052193da395,0x70256cf30b1918bf,0xa71cfb3cf3912192,0x2312366cf0394908,0x38a249232320bf3f,0xf1d3986cf76cf019,0x960d30902d39019,0xd08214d63d06098a,0x60d238280695cf10,0x409109471d09d909,0x6098a090bb50929,0x6ebb1d0d9a0dc0d,0x302d09398083d908,0x3e6cfd6cf23c6cf0,0x309323232324d209,0x7cf7907cf060d70d,0x1d70d38a9a227cf1,0x20d07234d73d019f,0x90da0da23727a5cf,0x1d38d592b02d60d3,0x29448d2531343439,0xa12d3099a558d243,0x31c59b0d7d0d2598,0x73592722c3e1d259,0x2d0912d27da3da2,0x76f6377dff3fde2f,0x30377cf03c68f632,0x390b307308327369,0xd30997cf38a87cf,0x244f004fee2f0197,0x27f376fb5cf87d07,0xa0737190703a7cf7,0xf60f7f60f397fa0f,0xd7cf309c7cfb7cf7,0x2670d12df7cfe7cf,0x397d282104f8fe2f,0x3828209d68f6c5cf,0xcf70d09f60f09282,0x938cf28cf618cf08,0x630d30cfb671b676,0xf362f2f69616093c,0xf48cf3cbf6096b27,0xf099978cf68cf58c,0xcf61698cfa7cf88c,0x8cf1b8cf646b94a8,0x49e8cf56d8cf465c,0x8cfc1d61b4d49699,0x1fe11f99091612bf,0x2f622f1f2f522fd2,0x4dc24f304f773f3f,0x968d6f7d6fba6fb,0xdaf6996996996996,0xfe3bf12bf30bf99c,0xd0cf6fbbfb9bf46b,0x96d3cfd2cf9991cf,0x609cf798cf677cf9,0xcfb655d39919cf69,0x64f2f6961d3c6090,0x60609399096c27f3,0x9609939cf69929cf,0x3997909343997965,0x6131a779639949cf,0xf39959cf38979093,0x8ff76f769676969c,0x9fa8779048cf847,0x2889cf79cf709747,0x6f769fa097796968,0x929cf58cf8578f08,0xa9cf99cf70970937,0xf671b671b5f2f878,0x79968cf678f39186,0x93918789799371a3,0x4f76f2f696396b70,0x3286f776f671b640,0xf78cf09778f6d27f,0xf0949cf371a7939c,0xcf79cf5cbf09759c,0xb9cfb7cf096b3999,0x471fe21f021fdb0f,0x873ff13f7f2f722f,0x6f876f49d24f504f,0x9f68f477f827fca,0xf69fe59f139f529f,0xaf50af0f9f49c99f,0x1caf0917afd5afd3,0xbf56bff3bf32bf49,0xcf49e0cf091cbfc9,0x9649096bb9cf0987,0xf976f6604f78f2f6,0xf09878f6e27f3386,0x9769cf091379188c,0x7cfa9cf89cf6cbf0,0x9d9cffac9cf099ac,0x64d44d83d061f1d0,0x7371979645d15d07,0x9cf79e9cf6302d09,0x5d793df1d370acff,0xf7795998cf395d62,0xd302d0970d39ab9c,0xacf792acf1acf630,0x66b9a0970d24acf3,0x9a5d67254d7a3d2,0x71d609e5d237279,0x6f060d916acf5acf,0xd0d98acf7acf0688,0x60900901606eb35,0x60bacfd9aacf9acf,0x89bc04fff2f0c9cf,0x906986f06eb10d0,0x405cacf010464016,0x49eacf50294dacf0,0x141d61013b0490d9,0xd9d04f003f0d909,0x1960096577fdb5f,0xcf6050bfd90619d9,0xd96e3cfe2cfd90f0,0x90bcffacfc9cf60,0x389d91bcf8934313,0x9d94638190803196,0xbcf4bcf3bcf2bcf0,0x3d93d908063d915,0x708568d0092bcf4,0x5acf090808080808,0x9568d3bcf0949acf,0x676cf7bcf09f5d0,0x6f08444fc04f8bcf,0x838190806337fa8,0x1f4fb0f9bcf09398,0xff5d544fabcf2967,0xff27ffa6f486f0c4,0x9f4629f09a78f677,0xafe3af1f9f4f5d6d,0xcff5da1cf2940937,0x976cff5d09f3cff2,0x9404bcf890bbcf0,0x8080fa8080968d0,0xaacf6acf09080808,0xd092968d5bcf1bcf,0xd9cf86cfcbcf0906,0x8644fdbcfff2f06,0x38190806437fb86f,0xf0c0febcf0939808,0xfbcf5771ff21f221,0xf586f1c4f06d744f,0x9b78f777f037f0b6,0xd9f06d7d9f5729f0,0x5aff3af70af2f9fc,0xb1cf52caf0947afe,0x6d0904cf03cf06d,0xcf0ccfd9cf0986cf,0xbcf8d989bacfd91c,0x3f390980981cbcf7,0x81939c86f089b810,0xa80de0d019398193,0x930320131d013b00,0x405234013430a21,0x99a12d3098a20405,0xd7f0d69612d3f1d0,0x93c621d30cfb9990,0x87409139979161d0,0x6b49096b409509fa,0x5997cf3099af1d09,0xccf23bbcf73facf,0xf033ccf832ccf039,0x86fe04f403f394cc,0x9730832303c78f66,0xf6ccf5ccf30960d3,0xf0da0bcf19c7df7c,0xd391ccfdaebcf9bc,0x8ccf797ccf012d60,0x4f503f0190979ccf,0x9737190707844ff0,0xcf618d318cfaccf0,0xeccfdccf23cccfbc,94441468707509773,0xf38d791238282682,0x92dcf1dcf0dcffcc,0x93dcf593e6ffe7f3,0x75dcf4dcff7de7d7,0xd3dcf5937327230d,0xcf7dcf6dcf091d38,0x59bdcfadcf9dcf8d,0xf259f78f25935906,0x31c59ddcf7597cdc,0x6022c359365d259,0xffdcfedcf7592b36,0xecf59316b6f3cf8,0x59375922ecf1ecf7,0xecf59359f7de7d3,0x6ecf5ecf4ecf3ecf,0xaecf9ecf8ecf7ecf,0xeecfdecfcecfbecf,0x7cf2acfe9cf1acf,0xf2fecf593593c6cf,0xfcf2414f0fcf7a03,0x931c3fcf22fcf9a1,0x2c9e8f320d24fcf5,0x88f32514fb03f32,0xfbf9cbf9e8f188f2,0xccf7ccf1acf07cf0,0x45fcf592bf7de7db,0xf58fcf7fcf596fcf,0xcf29bfcfafcf49fc,0x1efcf5949dfcf5cf,0x1c4d4900dfffcf59,0xf590910dfd1d3b8f,0x51d5d5f1e4d3b20d,0x3fa22f031f321f59,0x4f944f614fb73fc0,0xc6f1c6f2b6fc4d3c,0x829fe4d1f7f0f7f2,0xf5af90aff99f069f,0x70bffdaf3caf09af,0xd9bf66bf24bf42bf,0x1cfeebf4dbf8cbf,0xf4cf14cf13cfc1cf,0x2ccf2acfe9cfc6cf,0xf30df594338dcccf,0x36af60df50df740d,0xf7170df359123af3,0xecf63759290df80d,0xdf794313470df33,0x59b0dfa71f38959a,0x279323288f79d03f,0x593137939a73c0df,0x39f0dfe0df79d0df,0x3434ecf6b0af0baf,0x37327211df7401df,0x1df01df795943591,0x3592759359131df2,0xd7941df593437932,0xecf085bf9abf3958,0xf2732727551df795,0xd2451df797ecf7dc,0x779ae8f272727578,0xdad5d271fbfacbf2,39]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := az stop_W 8 [0x32e9106432e91087,0x1088432510891e84,0x6432f910874325f9,0x25108c1e8432f910,0x432d1e5108843]
theorem stop_l_8_15 : ae true stop_T 8 stop_d_8_15 := ap (nl := 3220) (nx := stop_x_7) (aA stop_P_8 284 [0xecf8dcf6dcf4dcf3,0x43480df8ecf6ecf1,0xdf2578d58d221df3,0xcf3acf81df788d71,0xf3c0fd6cf17cf3f9,0x272414f791df2b71,0xf3388f2977f3096f,0xbfa1df2737272be8,0x8ccf3acf17cf391f,0xf29c71f44c0fdccf,0x6f4c4f88da44fb1d,0x8fa77f537f3b6f19,0xf4929f5e8f298fd7,0xf04af4f9f488d9d9,0x88dd1cf294aaf57a,0xd6cf05cf24cf23cf,0x5935348d3ccff9cf,0xf00cf3948d79c1df,0xdf7439ecf9dcf34b,0x479becf0273272d1,0xf27272d1df78d752,0xda27da2da2779ce8,0xdcfadcf5dcf27da2,0xdfcecfaecf2ecfb,0xd231df11dfa0df39,0x798de1df22978d48,0x7cf30acf4acff1df,0x3f2d71f5c0fe6cf2,0xf3296f27202df7a0,0x272de8f3488f2b77,0x27cf397da3da2737,0x6c0feccf9ccf4acf,0x2df5e71f131f521f,0x396f5c4f98db44f1,0xe78fc77f637f4b6f,0xd9f5a29f6e8f398f,0xa0af5f9fdd9f98da,0x19af67af06af14af,0x98de1cf54caf5aaf,0xe6cf15cf34cf33cf,0xdf59358d4ccf0acf,0xcf3942df32df7922,0xdf79decf59c2cf93,0x327234929ae1df71,0x1df25989eecf5927,0x27279a24921f1df8,15341861159]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15)
theorem stop_l_8 : ae true stop_T 8 stop_d_8 := (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15)
def stop_x_8 := ag stop_d_8
theorem stop_n_8 : 872 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[0,12,15,22,26,14,8,66,45,56,43,217,218,361,362,496],[497,69,81,71,72,101,92,958,959,961,962,978,979,980]]
def stop_d_9_0 : List (List Nat) := az stop_W 46 [0x582d107432510dc7,0x7b7432510b1d7432,0x6643251067432510,0x74322dd510743210,0x4321029643251029,0x5100c7432510bad7,0x7743251042d7432,0x7490d32510743251,0x32510bc743251079,0x3251074325101974,0x1d743251089775d4,0x32513dd074325106,0x104dd74322c51074,0x7432510f0d74325,0x2510a6d74325141d,0x51074325152d0743,0x743251022d748c32,0x251d2d07432510ec,0x85d7ac432510743,0x7432510fc743251,0x2510c1d74325f2d1,0x2510743254a10743,0xa74325108a742a3,0x74325c9107432510,0x32510ba7ea432510,0xab51074325105a74,73826472457266]
theorem stop_l_9_0 : ae true stop_T 9 stop_d_9_0 := ap (nl := 872) (nx := stop_x_8) (aA stop_P_9 1737 [0x90f290f190f01020,0x90f690f590f490f3,0x90fa90f990f890f7,0x90fe90fd90fc90fb,0x10404041a0f0a0ff,0x74a0f03a0f202a0f,0xa0f7a0f6a0f5a0f0,0xa0fba0faa0f9a0f8,0xffa0fea0f6da0fc,0xf3b0f2b0f1b0f00b,0xf0404040404014b0,0x8b0f7b0f66b0f5b0,0xb0fbb0fab0f09b0f,0xfb0f10eb0f2db0fc,0xc0f2c0f1c0f0c0f0,0xc0f6c0f5c0f4c0f3,0xc0fac0f9c0f8c0f7,0xc0fec0fdc0fcc0fb,0x1212d0f1d0f0d0ff,0x131014d0f013d0f4,0x8d0f7d0f6d0f5d0f,0xfcd0fbd0f0392910,0xf010fd0f1ed0fdd0,0x13e0f2e0f1e0f0e0,0xf6e0f5e0f4e0f10,0xfae0f09e0f8e0f7e,0xfee0fde0fce0fbe0,0xf1f0f39290f0ffe0,0xf014f0f013f0f2f0,0x8f0f7f0f6f0f15f0,0xf0fbf0faf0f09f0f,0x1fff0fef0fdf0fc,0x1f301f201f101f0,0x1f701f601f501f4,0x1f01f0f202901f8,0x1fd01fc01fb01fa,0x601111f011ff01fe,0x311f211f23202024,0x10392920511f411f,0x11f811f711f611f0,0xf260606060a11f29,0x11fd11fc11f20b11,0x1f121f0021ff11fe,0x1f521f421f321f22,0x1f821f3929721f62,0xfb21f2a21f020292,0xf21f0e21fd21fc21,0x331f231f131f031f,0x731f631f531f431f,0xb31fa31f931f831f,0x21f1e31fd31fc31f,0x1f141f041ff31f08,0x1f441f341f010124,0x303030301641f54,0x1f941f841f741f03,0x1fd41fc41fb41fa4,0x1f151f051ff41fe4,0x1f0451f10351f225,0x1f851f751f651f55,0x1fc51fb51fa51f95,0x1f061ff51fe51fd5,0x3461f361f261f16,0x861f761f661f561f,0xd61fc61fb61f5949,0x1f071f0f61fe61f4,0x471f2371f1271f17,0x7771f03671f1571f,0xf0a71f3971f871f0,0xfe71fd71fc71fb71,0xf281f181f081ff71,0xfaf0fbd0f5b0f1a0,0xf5949381ff21f611,0xf781f681f581f481,0xfb81fa81f981f881,0xff81fe81fd81fc81,0xf391f291f191f091,0xf791f691f591f491,0xfb91fa91f991f891,0xff91fe91fd91fc91,0xf2a1f1a1f0a1f381,0xf5a1f024a1f013a1,0xf9a1f8a1f7a1f6a1,0xfca1fba1faa1fb61,0xf5949fa1fea1fda1,0xb1f02b1f41b1f0b1,0x16b1f5b1f24b1f13,0x9b1f038b1f037b1f,0xdb1fcb1fbb1fab1f,0xcd0f0c1ffb1feb1f,0x5949031f711fbf0f,0x4c1f3c1f2c1f1c1f,0x8c1f7c1f6c1f5c1f,0xcc1fbc1fac1f9c1f,0xd1ffc1fec1fdc1f,0x4d1f3d1f2d1f1d1f,0x8d1f7d1f6d1f5d1f,0xcd1fbd1fad1f9d1f,0xfd1f10ed1f2dd1f,0x2e1f1e1f0e1f0b1f,0x5e1f4e1f1c1f3e1f,0x9e1f8e1f7e1f6e1f,0xde1fce1fbe1fae1f,0x2f1f7969fe1fee1f,0xf1f5f1f44f1f3f1f,0xf19f1f8f1f7f1f06,0xf1f1cf1fbf1f2af1,0xc71fff1f3ef1f03d,0xab1f202f102f002f,0xf0fdd0f0402f302f,0xc1f481f131f811fc,0x2f602f7969502f2,0x2fa02f902f802f7,0x2fe02fd02fc02fb,0x12f212f112f012ff,0x12f612f512f412f3,0x12fa12f912f812f7,0x12fe12fd12fc12fb,0x22f122f022f502ff,0x10522f5422f322f2,0x5822f722f02622f0,0xf1fb22fa22f0922f,0x454d22fc22f79692,0x51f22f252e22f150,0x232f132f07032f03,0x2f432f081f5332f3,0xf0732f632feb1f53,0xf231f911fdf0fed0,0xf832f79693c1f581,0x5c32fb32fa32f932,0x42ff32fe32fd32f0,0x42f342f242f142f0,0xf742f0642f542f54,0x2fa42f5942f05842,0x2f10d42f20c42fb4,0xf152f052ff42f0e4,0xf352f832fc22f252,0xf752f652f552f452,0xfb52fa52f952f852,0x52f01e52fd52fc52,0x101262f162f062ff,0x62f562f462f362f0,0x762ffd0f24c0f46,0x932f602f4c1f681f,0x2f203962f862f242,0x2fd62fc62fb62fa6,0xf172f072ff62f0e6,0x2572f472f372f272,0x72f872f772f672f0,0x72fb72fa72f02019,0x3101e72f401d72fc,0x82f182f082ff72f4,0xf5c1f781f0a11f12,0x382f14101a32f702,0x82f682f0582f482f,0x82fa82f982f882f7,0x82fd82f0102c82fb,0x92f192f092ff82fe,0x92f592f492f392f2,0x92f992f892f792f6,0xfd92fc92fb92f03a,0x4030303030301e92,0x1a2f0a2f6f92f040,0xa2f4a2f3a2f02a2f,0xf7a2f0401026a2f5,0xfba2faa2f9a2f8a2,0xffa2fea2fda2fca2,0xf3b2f2b2f1b2f0b2,0xe0f5c0f45b2f4b2,0x1f881f0331f6ef0f,0xb32f802f06b2f46c,0xf607b2f9a2f192f4,0xf6ab2f2419b2f8b2,0x434db2f0cb2fbb2,0x1c2f0c2ffb2feb2f,0xc2f4c2f43c2f2c2f,0x8c2f27c2f6c2f05,0xbc2fac2f0409c2f1,0xfc2fec2fdc2fcc2f,0x3d2f2d2f1d2f0d2f,0x7d2f6d2f5d2f4d2f,0x41429d2f4048d2f,0xd2fbd2f40ad2f347,0xf0431f6ff0f1e0fc,0x4c32f902f7c1f981,0x2fed2f60dd2fcc2f,0xf02e2f1e2f0e2ffd,0xf6e2f5e2f4e2f3e2,0xf01029e2f8e2f7e2,0xe2fce2f04be2fae2,0xf2f0f2ffe2fee2fd,0xf2f4f2f3f2f2f2f1,0xf48f2f7f2f6f2f5,0x531f6001f2e0f6c,0xf405a02f8c1fa81f,0xf2fce2f292f409f2,0x5df2fcf2fbf2f60a,0x3fff2f0ef2f2416,0x3f740103f434050,0x503f403f4303f52,0x803f0703f10603f2,0x3fb03fa03f04903f,0xf5f03fe03fd03fc0,0x404213f5113f0013,0x413f43404142313f,0x1f6101f3e0f0513f,0xfb02f9c1fb81f063,0x3f60613fa03f4d32,0x3fa13f913f813f71,0xfe13fd13fc13f0b1,0x1223f123f023ff13,0xfc81f0b11f323f10,73216698270022337,0x613faf2fdd2f7b2f,0x23f623f523f423f3,0xa23f923f823f3177,0x3f3034c23f30b23f,0x20033ff23fe23fd2,0x2fbc1fd81f04e0f,0x2606060606f32fd,0x3f333f233f133f32,0xf6b0fda0f590f43,0x41fc11f533f1017c,0xf0a1fe81fd51f897,0xf022fe02f4e1fcc1,0x862f10141352f042,0x2faa2ff92f89392f,0x2fde2fed2fdc2f8b,0x131891713fb03fbf,0x3f833f733f633f12,0xc33fb33f89a33f93,0x43ff33fe33fd33f,0xf28c0f6690f143f,0xf81fe51f99841f5e,0x43f25e1fdc1f1a1f,0x2f142f122ff02f02,0x2fba2f699492f645,0xf2c03f6ee2f420ec,0x43f99443f343f833,0x1743f99643f02325,0xb43fa43f943f843f,0xe43f101d43fc43f2,0xff43f12131a91014,0xf7b0fea0f790f053,0x51fa9941fd11f9c0,0xe1fec1f2a1f091ff,0x52f242f222f012f6,0xca2f0a2fa9592f15,0xfe2ffd2ffc2f9b2f,0x53f1813fd03fcf2f,0xf453fa9353f253f1,0xf853f753f653f553,0x24b53f202a53f953,0xfd53fc53f2132020,0xac0f6890ff53fe53,0x61f650fa41f6e0f2,0xe1ffc1f3a1f191f0,0x52f342f322f112f7,0x6650f6692f382f26,0xe03f0f2f0d2fda2f,0x50f163f063f153f2,0x63f463f363f263f6,0x90f863f763f663f5,0x101bc0f8b0ffa0f9,0x1fb9b41fe11f963f,0x1f0d1f6a1f291f16,0x2f442f422f212f8e,0x9792f962f1014175,0xd2fab2fea2f1a2fb,0x3fdf2f1f2f0e2f1,0xfa63f131b91913ff,0x63fc63f343f12b63,0xf073ff63fe63fb9d,0xf473f373f273f173,0xcc0f6a90f673f573,0xf261fc9c41f7e0f2,0xf9e1f1d1f7a1f391,0xf60773f2852f5312,0x2f2d2ffa2f6c9892,0xc63f933f2420652f,0x95a73f973fc9873f,0xf2c73f5b73f0232c,0x14f73f101e73fd73,0xf2183f083f131010,0x1dc0f9b0f0b0fb90,0x1f361fd9d41ff11f,0x2fae1f2d1f8a1f49,0x2fd9992f1952f541,0x2f3d2fbb2f0b2f2a,0x63f1a13f53f2f1e,0x3f483fd9383f283f,0x3f783f5683fd9558,0x24a83f202983f88,0xf1c83fb83f23202,0xe41f8e0f2ec0f6c9,0x9a1f591f461f750f,0x522f512fbe1f3d1f,0x92f482f2a52f542f,0xf4d2f1b2f6750f6a,0x283f253f2013f4f2,0xf83fe83f750fd83f,0x393f293f193f093f,0x21f201f9e0f0493f,0x691f593f303731f0,0x62f642f612f4d1f0,0x2fcb2f03043582fe,0xf31323b13fef2f2e,0xf163f353f443fa33,0xd83f383f873fd63,0x893f737793f693f3,0xf303b93fa93f993f,0x93f3031323034c93,0x1f301fae0f0e93fd,0xd1f0791f37831f12,0x82ff62f742f712f5,0xff2f3e2fdb2f0736,0x53f543fb33f3c13f,0x83f973fe63f263f4,0x3f0a3ff93f7e83f4,2768666]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := az stop_W 6 [0x2510eb7432ca5107,0x2510743492510743,0x874325105970943,275025]
theorem stop_l_9_1 : ae true stop_T 9 stop_d_9_1 := ap (nl := 872) (nx := stop_x_8) (aA stop_P_9 479 [0x31f221f401fbe0f0,0xf0891f373a3f3039,0xf072f842f812f6d1,0xe2feb2f073043782,0x3f31323d13f003f4,0x3f363f553f643fc3,0x3ff83f583fa73ff6,0x3f6a3f37305a3f4a,0xaa3f309a3f8a3f7a,0xca3fba3f31323034,0x31f321f501fce0f0,0xf05912f7d1f991fa,0x55e2ffb2f882f172,0x53f743fd33f3e13f,0x73093f5073f463f6,0xb0fd90fea3f5da3f,0x1fde0ffc0fab0f1,0x41fb31f421fe01f6,0xffa3f561f19f41f3,0x2b3f1b3f00b3fc71,0x8d1faa1fa91f3b3f,0x942f822fa12fce1f,0xa72f272f362fb52f,0x3f3a2f19b92f982f,0xb3f06b3f45b3f04b,0x2f5d2f0c2f2b2f47,0x3f113f203f5f2f6e,0x8b3f133f19823ff1,0x2bb3f1ab3f29b3f1,0x563f753f843fe33f,0x193f683fb73f173f,0x3f193db3f193cb3f,0xe9da3f6a3ff93f89,0x3f3c3f1a0a0c3ff9,0xaf9e96c3f5c3f4c,0xfbb0f2b0fe90f1a,0x1ff01f701fee0f0d,0xf8051f441fc31f52,0xfba1fc91fb91f661,0xfb12fde1fad1f9d1,0x7c3fc52fa42f5c12,0xf09c3feb1f508c3f,0xfa82fb72f372f462,0x1c2f3b2f4a2f8c92,0x23f56f2f7e2f6d2f,0xf4bc3f05450ac3f0,0x943ff33f233f8923,0x373f273f663f853f,0x251cc3f293f783f5,0xa3f8993f2dc3f15,0xffc3f3ec3f857a3f,0x4c3f71d3f83580d3,0xa4a3a2a56c3f5c3f,0x81f2a0c3f4a3c3f3,0x7d3f6d3f0505d3f0,0x1509d3f4548d3f05,0xf25cd3f2bd3fad3f,0x935fd3f1ed3fdd3,0x2a51e3ff9e930e3f,0xcb0f3b0ff90f2e3f,80924193210703119,0x151f541fd31f621f,0x1fe91fd91f761f09,0x2fee1fcd1fbd1fca,0xf472f562fd52f5d1,0xa2f09d92fb82fc72,0xe2f7d2f2c2f4b2f5,0x9a23f123f57f2f8,0x953fa43f043f333f,0x93f393f5473f763f,0xe90958a3f1a3f09a,0xe3f4e3f3e3f2a5f9,0x3f07e3fab1f6e3f5,0x3fbe3fae3f9e3f8e,0xfe3f0ee3fde3f4ce,0x3f2f3f21f3f0f3f1,0xf6f3f15f3f4f3f3f,0xa3a38f3fc20f37f3,0xa0f1e3f1a0a2e3f4,0xf0f2d0fdb0f4b0f0,0x31f721f111f901f0,0x61fc20f251f641fe,0xe1fdd1fda1ff91f8,0x42f922ff12fe12ff,0x72f662fe52fc42fb,0xa2fe92fc82fd72f5,0xe2f8d2f3c2f5b2f6,0x23f213f303f8f2f9,0x43f143f433fb23f2,0x73f573f863fa53fb,0x93f983f883fc73f6,0xa3f9a3f2a3fb93f4,0xe3f3e3f4a3a1a0ae,386036]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : ae true stop_T 9 stop_d_9 := (ad stop_l_9_0 stop_l_9_1)
def stop_x_9 := ag stop_d_9
theorem stop_n_9 : 52 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[145,146,147,148,149,150,151,152,153]]
def stop_d_10 : List (List Nat) := az stop_W 1 [70406406]
theorem stop_l_10 : ae true stop_T 10 stop_d_10 := ap (nl := 52) (nx := stop_x_9) (aA stop_P_10 53 [0x90fa90f876543210,0x90fd90fc90f240fb,0xa0f1a0f0a0ff90fe,0xa0f5a0f4a0f3a0f2,0xa0f9a0f8a0f7a0f6,0xa0fda0fca0fba0fa,0xb0f1b0f0b0ffa0fe,0xb0f5b0f4b0f3b0f2,0xb0f9b0f8b0f7b0f6,0xb0fdb0fcb0fbb0fa,0xc0f1c0f0c0ffb0fe,20417069298]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : bV true stop_R stop_T 11 := aJ stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 5623568772497075436
def wit : Circuit := ⟨[⟨.and, [0,4]⟩, ⟨.and, [6,2]⟩, ⟨.not, [7]⟩, ⟨.and, [8,4]⟩, ⟨.or, [9,5]⟩, ⟨.or, [6,3]⟩, ⟨.and, [8,11]⟩, ⟨.not, [10]⟩, ⟨.or, [12,13]⟩, ⟨.or, [2,10]⟩, ⟨.and, [0,15]⟩, ⟨.or, [16,1]⟩, ⟨.and, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 18) (p2 := 19) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change bV true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127253__k13

theorem PEqualNP.Outside.V_meta_127253__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623568772497075436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623568772497075436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127253__k13.upper, PEqualNP.Outside.V_meta_127253__k13.lower⟩
