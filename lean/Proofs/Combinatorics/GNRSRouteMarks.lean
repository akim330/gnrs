import Proofs.Combinatorics.GNRSRouteHot

/-!
# Hook labels and their protected targets

Use one label for each marked port. A matching supplies the unique
owner chord of each label, and hence the core to be reached. The
union of all cores is the target set for augmentation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {p q : Chord n} {U : Boxes V n} {I : Set V}

abbrev Mark (M : Family n) := {i : Fin n // Marked M i}

namespace Mark

def owner (i : Mark M) := i.property.choose

lemma mem (i : Mark M) : owner i ∈ M := i.property.choose_spec.1

lemma endpt (i : Mark M) : i.val ∈ owner i := i.property.choose_spec.2

lemma owns (i : Mark M) (m : Matching M) (hp : p ∈ M) (hi : i.val ∈ p) :
    owner i = p := m.unique (mem i) hp (endpt i) hi

lemma partner (m : Matching M) (i : Mark M) :
    ∃ j : Mark M, owner j = owner i ∧ j ≠ i := by
  obtain ⟨b,hb,ne⟩ := m.other (mem i) (endpt i)
  let j : Mark M := ⟨b,owner i,mem i,hb⟩
  exact ⟨j,owns j m (mem i) hb,fun eq => ne (congrArg Subtype.val eq.symm)⟩

/-- We only need an upper bound to apply the connectivity test. -/
lemma count (m : Matching M) : Nat.card (Mark M) ≤ 2 * M.card := by
  let A := M.biUnion id
  let g (i : Mark M) : A :=
    ⟨i.val,Finset.mem_biUnion.mpr ⟨owner i,mem i,endpt i⟩⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun z : A => z.val) e)
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  calc
    A.card ≤ ∑ p ∈ M, (id p).card := Finset.card_biUnion_le
    _ = ∑ _p ∈ M, 2 := Finset.sum_congr rfl fun _ hp => m.two _ hp
    _ = _ := by simp [Nat.mul_comm]

end Mark
open Mark

/-- The protected target set. -/
def targets (M : Family n) (U : Boxes V n) : Set V :=
  {x | ∃ p ∈ M, x ∈ (U p).core}

/-- Inside an individual reserve the protected vertices are
precisely the vertices of its own core. -/
lemma Packing.own_target (w : Packing G H f M U) (hp : p ∈ M) {x : V}
    (hx : x ∈ (U p).body) (t : x ∈ targets M U) : x ∈ (U p).core := by
  obtain ⟨q,hq,s⟩ := t
  by_cases e : p = q
  · rwa [e]
  exact (Set.disjoint_left.mp (w.apart p hp q hq e) hx ((w.holds q hq).inside s)).elim

/-- For every marked point choose an actual hook to its first
contact with a target. Use the singleton source set for trimming. -/
lemma Packing.select (w : Packing G H f M U) (i : Mark M) :
    ∃ z ∈ (U (owner i)).core, ∃ a : Arm H (Set.range f) (targets M U) z,
      a.tip = f i ∧ nodes a.path ⊆ (U (owner i)).body := by
  obtain ⟨x,hx,e⟩ := (w.holds _ (mem i)).hook _ (endpt i)
  obtain ⟨P,c,s⟩ := e.symm.line
  have start : x ∈ targets M U := ⟨owner i,mem i,hx⟩
  obtain ⟨z,hz,a,d⟩ := last_target (S := {f i}) (s := f i) rfl c.last c.chain c.nd
    ⟨x,c.start,start⟩
  have tip : a.tip = f i := a.source
  exact ⟨z,w.own_target (mem i) (s (d a.line.start)) hz,
    ⟨a.tip,⟨i,tip.symm⟩,a.path,a.line,a.clean⟩,tip,d.trans s⟩


#print axioms Mark
#print axioms Mark.owner
#print axioms Mark.mem
#print axioms Mark.endpt
#print axioms Mark.owns
#print axioms Mark.partner
#print axioms Mark.count
#print axioms targets
#print axioms Packing.own_target
#print axioms Packing.select

end GNRS.Route
