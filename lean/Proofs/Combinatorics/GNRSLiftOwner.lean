import Proofs.Combinatorics.GNRSLiftClaim

/-!
# Coherent assignment of deleted components

Make the choice once for the whole component and use exactly that
choice at every interior vertex. A component with no relevant port
may remain unassigned. Every assigned component touches its owner.
-/

noncomputable section
open scoped Classical
namespace GNRS.Lift
open SimpleGraph Disc Set

variable {I V : Type*} {F : SimpleGraph I} {G H : SimpleGraph V}
  {D K C L S : Set V} {B : I → Set V} {i j k l : I} {x y z : V}

def Eligible (F : SimpleGraph I) (B : I → Set V) (S : Set V) (i : I) : Prop :=
  Covers F B S i ∧ (S ∩ B i).Nonempty

/-- Single choice, even for infinitely many labels. -/
def pick (F : SimpleGraph I) (B : I → Set V) (S : Set V) : Option I :=
  if h : ∃ i, Eligible F B S i then some h.choose else none

lemma picked (h : pick F B S = some i) : Eligible F B S i := by
  unfold pick at h
  split at h
  next e =>
    rw [← Option.some.inj h]
    exact e.choose_spec
  contradiction

lemma Model.pick_one [Finite V] (M : Model F H K B) (small : S.ncard ≤ 3)
    (free : ∀ i j k, F.Adj i j → F.Adj j k → ¬ F.Adj k i) (a : Request F B S i j) :
    pick F B S = some i ∨ pick F B S = some j := by
  have ex : ∃ k, Eligible F B S k := by
    obtain ⟨x,hx,u,y,hy,v,_⟩ := a.2
    rcases M.cover small free a with c | c
    · exact ⟨i,c,x,hx,u⟩
    exact ⟨j,c,y,hy,v⟩
  unfold pick
  rw [dite_eq_left ex]
  exact (ex.choose_spec.1 _ _ a).imp (congrArg some) (congrArg some)

/-- The territory of a named branch in the uncompressed graph. -/
def territory (F : SimpleGraph I) (G : SimpleGraph V) (D K : Set V)
    (B : I → Set V) (i : I) : Set V :=
  B i ∪ {z ∈ D \ K | pick F B (ports G K (part G (D \ K) z)) = some i}

lemma Model.separate (M : Model F H K B) (ne : i ≠ j) :
    Disjoint (territory F G D K B i) (territory F G D K B j) := by
  apply Set.disjoint_left.mpr
  rintro z (u|⟨a,b⟩) (v|⟨c,d⟩)
  · exact Set.disjoint_left.mp (M.apart _ _ ne) u v
  · exact c.2 (M.inside i u)
  · exact a.2 (M.inside j v)
  exact ne (Option.some.inj (b.symm.trans d))

lemma part_eq (h : y ∈ part G S x) : part G S y = part G S x := by
  change Via G S x y at h
  ext z
  exact ⟨fun u => h.trans u,fun v => h.symm.trans v⟩

lemma lift_part (h : pick F B (ports G K (part G (D \ K) x)) = some i) :
    part G (D \ K) x ⊆ territory F G D K B i := by
  intro y u
  exact .inr ⟨part_sub G _ _ u,by rwa [part_eq u]⟩

/-- Every requested torso link is an actual edge, or its entire
interior is assigned to one of its ends. -/
lemma Model.link [Finite V] (M : Model F (torso G (D \ K)) K B)
    (small : Small G D K) (free : ∀ i j k, F.Adj i j → F.Adj j k → ¬ F.Adj k i)
    (hx : x ∈ B i) (hy : y ∈ B j) (ij : i = j ∨ F.Adj i j)
    (e : (torso G (D \ K)).Adj x y) :
    G.Adj x y ∨ ∃ C, Body G x y C ∧
      (C ⊆ territory F G D K B i ∨ C ⊆ territory F G D K B j) := by
  rcases e.2 with u|⟨C,s,c⟩
  · exact .inl u
  obtain ⟨z,hz⟩ := Disc.inhabited c.conn
  let A := part G (D \ K) z
  have sub : C ⊆ A := fun _ h => Via.along c.conn s hz h
  have size := small A (part_sub _ _ _) (part_connected G (s hz))
  have a : Request F B (ports G K A) i j := by
    obtain ⟨u,hu,l⟩ := c.left
    obtain ⟨v,hv,r⟩ := c.right
    exact ⟨ij,x,⟨M.inside i hx,u,sub hu,l⟩,hx,y,⟨M.inside j hy,v,sub hv,r⟩,hy,e.ne⟩
  exact .inr ⟨C,c,(M.pick_one size free a).imp
    (fun b => sub.trans (lift_part b)) (fun b => sub.trans (lift_part b))⟩


#print axioms Eligible
#print axioms pick
#print axioms picked
#print axioms Model.pick_one
#print axioms territory
#print axioms Model.separate
#print axioms part_eq
#print axioms lift_part
#print axioms Model.link

end GNRS.Lift
