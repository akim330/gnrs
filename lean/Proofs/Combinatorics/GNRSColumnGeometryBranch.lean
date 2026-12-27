import Proofs.Combinatorics.GNRSColumnGeometryFrontier

/-!
# The first separation of two rooted leaves

The leaves are the original vertex columns and both arms of every
non-tree edge. At an ancestor x of a leaf, the port names the first
edge from x towards the leaf. The vertex column at x itself uses x
as a separate symbol. Two different leaves have just one common
ancestor at which their ports differ.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  (R : Root G l o) {x y z : V} {a b : R.Index}

omit [Fintype V] in
/-- A proper ancestral path exits x at a child of x. -/
lemma child_exists (h : R.Ancestor x y) (ne : x ≠ y) :
    ∃ z, z ≠ o ∧ R.parent z = x ∧ R.Ancestor z y := by
  unfold Ancestor at h
  have hn := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hn
    exact (ne hn.symm).elim
  | succ n =>
    rw [he, Function.iterate_succ_apply'] at hn
    refine ⟨R.parent^[n] y, ?_, hn, n, rfl⟩
    intro eq
    rw [eq, R.fixed] at hn
    exact Nat.find_min h (show n < Nat.find h by omega) (eq.trans hn)

/-- Distinct children cannot both lie on a single ancestral path. -/
lemma child_unique {v : V} (px : R.parent x = v) (py : R.parent y = v)
    (hx : R.Ancestor x z) (hy : R.Ancestor y z) (nx : x ≠ o) (ny : y ≠ o) : x = y := by
  have bound {a b : V} (ha : R.Ancestor a b) (pa : R.parent a = v)
      (pb : R.parent b = v) (na : a ≠ o) (ne : a ≠ b) : False := by
    obtain ⟨n,hn⟩ := ha
    cases n with
    | zero => exact ne hn.symm
    | succ n =>
      rw [Function.iterate_succ_apply, pb] at hn
      have lt := R.decreases na
      rw [pa] at lt
      exact lt.not_ge (R.ancestor_height (x := a) (y := v) ⟨n,hn⟩)
  by_contra ne
  exact (R.comparable hx hy).elim (fun h => bound h px py nx ne)
    (fun h => bound h py px ny (Ne.symm ne))

/-- The first port is either an actual child or the final symbol
at the base of the column. -/
def port (x : V) (a : R.Index) : V :=
  if h : ∃ z, z ≠ o ∧ R.parent z = x ∧ R.Ancestor z (R.base a) then h.choose
  else R.base (R.mate a)

lemma port_child (ha : R.Ancestor x (R.base a)) (ne : x ≠ R.base a) :
    R.port x a ≠ o ∧ R.parent (R.port x a) = x ∧ R.Ancestor (R.port x a) (R.base a) := by
  have h := R.child_exists ha ne
  unfold port
  rw [dite_eq_left h]
  exact h.choose_spec

lemma port_eq (hz : z ≠ o) (pz : R.parent z = x) (ha : R.Ancestor z (R.base a)) :
    R.port x a = z := by
  have h : ∃ v, v ≠ o ∧ R.parent v = x ∧ R.Ancestor v (R.base a) := ⟨z,hz,pz,ha⟩
  unfold port
  rw [dite_eq_left h]
  exact R.child_unique h.choose_spec.2.1 pz h.choose_spec.2.2 ha h.choose_spec.1 hz

lemma port_base (a : R.Index) : R.port (R.base a) a = R.base (R.mate a) := by
  unfold port
  split
  · rename_i h
    obtain ⟨v,hv,pv,ha⟩ := h
    have lt := R.decreases hv
    rw [pv] at lt
    exact (lt.not_ge (R.ancestor_height ha)).elim
  · rfl

omit [Fintype V] in
/-- The paired bases of an arm identify its directed non-tree edge. -/
lemma tip_edge (ha : a ≠ R.mate a) : G.Adj (R.base a) (R.base (R.mate a)) ∧
    R.parent (R.base a) ≠ R.base (R.mate a) ∧ R.parent (R.base (R.mate a)) ≠ R.base a := by
  cases a with
  | inl => exact (ha rfl).elim
  | inr d => exact ⟨d.val.adj, d.property⟩

omit [Fintype V] in
lemma tip_inj (h : R.base a = R.base b) (k : R.base (R.mate a) = R.base (R.mate b)) :
    a = b := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl h
    | inr d => exact (d.val.fst_ne_snd (h.symm.trans k)).elim
  | inr c =>
    cases b with
    | inl y => exact (c.val.fst_ne_snd (h.trans k.symm)).elim
    | inr d => exact congrArg Sum.inr (Subtype.ext (Dart.ext _ _ (Prod.ext h k)))

/-- A port at the base is never an actual child. -/
lemma port_terminal (a : R.Index) (hz : z ≠ o) (pz : R.parent z = R.base a) :
    R.port (R.base a) a ≠ z := by
  rw [R.port_base]
  intro eq
  by_cases ha : a = R.mate a
  · have zx : z = R.base a := eq.symm.trans (congrArg R.base ha.symm)
    exact (R.step z hz).1.ne (zx.trans pz.symm)
  · exact (R.tip_edge ha).2.2 ((congrArg R.parent eq).trans pz)

/-- An arm never exits toward the parent of the current vertex. -/
lemma port_edge (anc : R.Ancestor x (R.base a)) (ha : a ≠ R.mate a) :
    G.Adj x (R.port x a) ∧ R.parent x ≠ R.port x a := by
  by_cases eq : x = R.base a
  · subst x
    rw [R.port_base]
    exact ⟨(R.tip_edge ha).1,(R.tip_edge ha).2.1⟩
  obtain ⟨hz,pz,_⟩ := R.port_child anc eq
  have e := (R.step _ hz).1
  rw [pz] at e
  refine ⟨e.symm, ?_⟩
  intro h
  have lt := R.decreases hz
  rw [pz, ← h] at lt
  exact lt.not_ge (R.ancestor_height (R.parent_ancestor x))

/-- All descendants of y have the same exit at a proper ancestor x. -/
lemma port_shared (h : R.Ancestor x y) (ne : x ≠ y)
    (ha : R.Ancestor y (R.base a)) (hb : R.Ancestor y (R.base b)) :
    R.port x a = R.port x b := by
  obtain ⟨z,hz,pz,anc⟩ := R.child_exists h ne
  exact (R.port_eq hz pz (R.trans anc ha)).trans (R.port_eq hz pz (R.trans anc hb)).symm

/-- The two leaves have different exits at this common ancestor. -/
def Fork (a b : R.Index) (x : V) : Prop :=
  R.Ancestor x (R.base a) ∧ R.Ancestor x (R.base b) ∧ R.port x a ≠ R.port x b

lemma fork_unique (hx : R.Fork a b x) (hy : R.Fork a b y) : x = y := by
  by_contra ne
  rcases R.comparable hx.1 hy.1 with h | h
  · exact hx.2.2 (R.port_shared h ne hy.1 hy.2.1)
  · exact hy.2.2 (R.port_shared h (Ne.symm ne) hx.1 hx.2.1)

/-- Maximize height over common ancestors. Equal ports would either
identify the two leaves or yield a higher common ancestor. -/
theorem fork_exists (ne : a ≠ b) : ∃ x, R.Fork a b x := by
  let S := Finset.univ.filter (fun x => R.Ancestor x (R.base a) ∧ R.Ancestor x (R.base b))
  have mem (x : V) : x ∈ S ↔ R.Ancestor x (R.base a) ∧ R.Ancestor x (R.base b) := by
    simp [S]
  obtain ⟨x,hx,highest⟩ := S.exists_max_image (distance G l o)
    ⟨o, (mem _).mpr ⟨R.reaches_root _, R.reaches_root _⟩⟩
  obtain ⟨ha,hb⟩ := (mem x).mp hx
  refine ⟨x,ha,hb,?_⟩
  intro eq
  by_cases ea : x = R.base a
  · subst x
    by_cases eb : R.base a = R.base b
    · apply ne
      apply R.tip_inj eb
      rw [← R.port_base, ← R.port_base b, ← eb]
      exact eq
    obtain ⟨hz,pz,_⟩ := R.port_child hb eb
    exact R.port_terminal a hz pz eq
  obtain ⟨hz,pz,anc⟩ := R.port_child ha ea
  by_cases eb : x = R.base b
  · subst x
    exact R.port_terminal b hz pz eq.symm
  have anc' := (R.port_child hb eb).2.2
  rw [← eq] at anc'
  have lt := R.decreases hz
  rw [pz] at lt
  exact lt.not_ge (highest _ ((mem _).mpr ⟨anc,anc'⟩))


#print axioms child_exists
#print axioms child_unique
#print axioms port_child
#print axioms port_eq
#print axioms port_base
#print axioms tip_edge
#print axioms tip_inj
#print axioms port_terminal
#print axioms port_edge
#print axioms port_shared
#print axioms fork_unique
#print axioms fork_exists

end GNRS.Column.Root
