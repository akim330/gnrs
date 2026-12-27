import Proofs.Combinatorics.GNRSRouteSplit

/-!
# Forcing the middle segments past all outer layers

In an annular graph choose many connected layers and radial paths.
Only their incidence and disjointness properties matter. The small
separator misses a layer and a radial path meeting that layer, so
the missing layer stays entirely on the side of the ports. The
barrier argument then forces every middle into the inner region.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

variable {d k : ℕ} {S T X Y J : Set V}

/-- A family of disjoint connected layers meets a transversal
family of disjoint spokes from the ports. -/
structure Layers (H : SimpleGraph V) (S : Set V) (d : ℕ) where
  layer : Fin d → Set V
  spoke : Fin d → Set V
  layers : ∀ i, (H.induce (layer i)).Connected
  spokes : ∀ j, (H.induce (spoke j)).Connected
  separate : ∀ i j, i ≠ j → Disjoint (layer i) (layer j)
  different : ∀ i j, i ≠ j → Disjoint (spoke i) (spoke j)
  starts : ∀ j, (spoke j ∩ S).Nonempty
  meet : ∀ i j, (layer i ∩ spoke j).Nonempty

/-- Some member of a family of disjoint sets misses any set
smaller than the number of members. -/
lemma untouched [Finite V] (P : Fin d → Set V) (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (size : C.ncard < d) : ∃ i, Disjoint (P i) C := by
  by_contra! bad
  choose z l r using fun i => Set.not_disjoint_iff.mp (bad i)
  have inj : Function.Injective (fun i => (⟨z i,r i⟩ : C)) := by
    intro i j eq
    have h : z i = z j := congrArg (fun x : C => x.val) eq
    exact by_contra fun e => Set.disjoint_left.mp (dis i j e) (l i) (h.symm ▸ l j)
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at le
  exact size.not_ge le

lemma on_side (s : Grid.Separation H X Y) (c : (H.induce C).Connected)
    (d : Disjoint C (X ∩ Y)) (hx : x ∈ C) (a : x ∈ X) : C ⊆ X \ Y := by
  have apart (v : V) (h : v ∈ C) (k : v ∈ X) : v ∈ X \ Y :=
    ⟨k,fun t => Set.disjoint_left.mp d h ⟨k,t⟩⟩
  intro y hy
  refine propagate (P := fun u => u ∈ X \ Y) c hx (apart x hx a) ?_ hy
  intro u _ v hv e m
  apply apart v hv
  by_contra out
  have cover : v ∈ X ∪ Y := by rw [s.cover]; trivial
  exact s.apart u m v ⟨cover.resolve_left out,out⟩ e

lemma Layers.survives [Finite V] (P : Layers H S d) (s : Grid.Separation H X Y)
    (a : S ⊆ X) (b : T ⊆ Y) (small : (X ∩ Y).ncard < d) :
    ∃ i, Disjoint (P.layer i) T := by
  obtain ⟨i,h⟩ := untouched P.layer P.separate small
  obtain ⟨j,k⟩ := untouched P.spoke P.different small
  obtain ⟨x,r,t⟩ := P.starts j
  obtain ⟨y,l,u⟩ := P.meet i j
  have live := on_side s (P.spokes j) k r (a t)
  have all := on_side s (P.layers i) h l (live u).1
  exact ⟨i,Set.disjoint_left.mpr fun _ v e => (all v).2 (b e)⟩

/-- Every layer individually separates the outside of J from I.
The layers themselves need no order or orientation. -/
def Layers.shield (P : Layers H S d) (G : SimpleGraph V) (I J : Set V) : Prop :=
  ∀ i C, (G.induce C).Connected → (C ∩ I).Nonempty → Disjoint (P.layer i) C → C ⊆ J

lemma Packing.enters (w : Packing G H f M U) (m : Crooked M) (s : Band G H I f)
    (hp : p ∈ M) : ((U p).core ∩ I).Nonempty := by
  obtain ⟨r,⟨A⟩⟩ := w.initialize m s
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < p.card by rw [m.two _ hp]; decide)
  let i : Mark M := ⟨x,p,hp,hx⟩
  obtain ⟨j,e,nj⟩ := Mark.partner m.toMatching i
  have q := A.place j
  rw [e] at q
  rw [← Mark.owns i m.toMatching hp hx]
  exact A.must_enter w m s e nj.symm Subset.rfl (w.holds _ (Mark.mem i)).conn (A.place i) q

/-- All middles simultaneously lie beyond the protected outer
collar. The same packing works for every such layer family in H. -/
theorem Tight.inside [Finite V] (w : Tight G H f M U) (big : 4 ≤ M.card)
    (s : Band G H I f) (P : Layers H (Set.range f) d)
    (size : 2*M.card+2 ≤ d) (b : P.shield G I J) : targets M U ⊆ J := by
  obtain ⟨X,Y,c,a,t,le⟩ := w.separator big s
  obtain ⟨i,h⟩ := P.survives c a t (by omega)
  rintro x ⟨p,hp,hx⟩
  have sub : (U p).core ⊆ targets M U := fun _ z => ⟨p,hp,z⟩
  exact b i (U p).core (w.holds p hp).conn (w.enters w.crooked s hp)
    (h.mono_right sub) hx


#print axioms Layers
#print axioms untouched
#print axioms on_side
#print axioms Layers.survives
#print axioms Layers.shield
#print axioms Packing.enters
#print axioms Tight.inside

end GNRS.Route
