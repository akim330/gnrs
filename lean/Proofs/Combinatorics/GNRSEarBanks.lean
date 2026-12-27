import Proofs.Combinatorics.GNRSEarGate

/-!
# The two sides of the stable path in the local disk

The guarding set belongs to the outer bank. Every component of
the inner bank touches the shared arc W and avoids the guarding
set. Consequently the entire inner bank stays in the region where
the local and ambient graphs agree.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G H : SimpleGraph V} {S Z F K X A : Set V}
  {w : Arcs V} {L P : List V} {T : I → Set V}

namespace Arcs

/-- Components of the local graph reaching the inner arc off P. -/
def innerBank (w : Arcs V) (H : SimpleGraph V) (K : Set V) (P : List V) :=
  bank H (K \ nodes P) (nodes w.W)

/-- Components reaching the other local arc off P. -/
def outerBank (w : Arcs V) (H : SimpleGraph V) (K : Set V) (P : List V) :=
  bank H (K \ nodes P) (nodes (w.band w.Y))

/-- All ambient vertices outside the closed ear disk. -/
def outside (w : Arcs V) (H : SimpleGraph V) (S K : Set V) (P : List V) :=
  S \ (nodes P ∪ w.innerBank H K P)

end Arcs

/-- A choice of stable chord staying in the protected region. -/
structure Selected (G : SimpleGraph V) (S : Set V) (L : List V) (w : Arcs V)
    (Z : Set V) (H : SimpleGraph V) (K F : Set V) (P : List V) : Prop
    extends Gate G S L w Z H K F where
  split : Slice H K w.a w.c w.W (w.band w.Y) P
  path : nodes P ⊆ Z

namespace Selected

variable (s : Selected G S L w Z H K F P)
include s

lemma wall : F ⊆ w.outerBank H K P := by
  have sub : F ⊆ K \ nodes P := fun _ v => ⟨(s.guard v).1,fun p => (s.guard v).2 (s.path p)⟩
  intro x hx
  obtain ⟨y,hy,q⟩ := s.access x hx
  exact ⟨y,List.mem_append_left _ (List.mem_append_right _ hy),q.mono sub⟩

lemma marker (seed : Seed G w Z X T) (i : I) (off : Disjoint (nodes P) (T i)) :
    T i ⊆ w.outerBank H K P := by
  have sub : T i ⊆ K \ nodes P :=
    fun _ u => ⟨s.sub (seed.near _ u),Set.disjoint_right.mp off u⟩
  intro x hx
  obtain ⟨y,ty,ay⟩ := (seed.spans i).1
  exact ⟨y,w.flank _ (.inl ay),Via.along (s.carry (seed.near _) (seed.buffers _)) sub hx ty⟩

lemma disk : nodes P ∪ w.innerBank H K P ⊆ Z := by
  refine union_subset s.path ?_
  intro x hx
  obtain ⟨w',hw',C,t,c,cx,cw⟩ := bank_access H (K \ nodes P) (nodes w.W) x hx
  have away : Disjoint C F := s.split.apart.mono t s.wall
  exact s.stay (t.trans ((bank_sub H _ _).trans sdiff_subset)) c cw
    (s.center (w.interior hw')) away cx

lemma right : w.outerBank H K P ⊆ w.outside H S K P := by
  intro x hx
  have k := bank_sub H _ _ hx
  exact ⟨s.ambient k.1,fun h => h.elim k.2 (Set.disjoint_right.mp s.split.apart hx)⟩

lemma contacts_off : nodes w.O ⊆ w.outside H S K P := by
  have inside : nodes w.O ⊆ S := by
    have old := s.rim
    rw [rotated_nodes s.old,w.rim_nodes] at old
    exact subset_union_right.trans old
  intro x hx
  refine ⟨inside hx,fun d => ?_⟩
  have y := s.contacts ⟨hx,s.disk d⟩
  have v : x ∈ nodes (w.band w.Y) := List.mem_append_left _ (List.mem_append_right _ y)
  exact (s.right (s.split.right_sub v)).2 d

lemma flank_off : nodes w.A ∪ nodes w.B ⊆ w.outside H S K P :=
  (w.flank _).trans (s.split.right_sub.trans s.right)

lemma on_local : K ∩ (nodes P ∪ w.outside H S K P) ⊆ nodes P ∪ w.outerBank H K P := by
  rintro x ⟨hx,d⟩
  have in_banks := hx
  rw [s.split.all] at in_banks
  rcases in_banks with p|b|a
  · exact .inl p
  · exact .inr b
  rcases d with p|o
  · exact .inl p
  exact (o.2 (.inr a)).elim

lemma cut_edges : ¬ Touch G (w.innerBank H K P) (w.outside H S K P) := by
  rintro ⟨x,hx,y,hy,e⟩
  have z := s.disk (.inr hx)
  have k := s.kept _ z _ hy.1 e
  exact hy.2 (Slice.closed hx k ((s.same _ z _ k).mp e))

lemma chord : Chord G w.a w.c P := by
  have eq (x y) (hx : x ∈ P) (hy : y ∈ P) :=
    s.same x (s.path hx) y (s.sub (s.path hy))
  have h := s.split.chord
  refine ⟨⟨h.first,h.last,h.chain.imp_of_mem_imp
    (fun x y hx hy => (eq x y hx hy).mpr),h.nd⟩,?_⟩
  intro x y z ord e
  exact h.induced ord ((eq x z (ord.subset (by simp)) (ord.subset (by simp))).mp e)

end Selected

#print axioms Arcs.innerBank
#print axioms Arcs.outerBank
#print axioms Arcs.outside
#print axioms Selected
#print axioms Selected.wall
#print axioms Selected.marker
#print axioms Selected.disk
#print axioms Selected.right
#print axioms Selected.contacts_off
#print axioms Selected.flank_off
#print axioms Selected.on_local
#print axioms Selected.cut_edges
#print axioms Selected.chord
end GNRS.Ear
