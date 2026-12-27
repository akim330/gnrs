import Proofs.Combinatorics.GNRSStripCarve

/-!
# Projecting the two initial bars and the protecting guards

A guard has both endpoints on the discarded arcs and is a genuine
simple path. The two initial bars have exactly the intended two
rim contacts. Under compression the traces of all these connections
remain disjoint, connected, and attached at the same endpoints.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V I : Type*} {G : SimpleGraph V} {D K X Y R A : Set V}
    {d : Corners V} {B : I → Set V} {x y : V}

lemma thread_proj (h : Thread G D R x y A) (rim : R ⊆ K) :
    Thread (torso G (D \ K)) K R x y (A ∩ K) := by
  have left : x ∈ A ∩ K := ⟨h.left,rim h.first⟩
  exact ⟨inter_subset_right,project h.sub h.conn ⟨x,left⟩,left,⟨h.right,rim h.last⟩,
    h.first,h.last,h.ne,fun v m => h.ends v m.1⟩

/-- Initial bars X, Y and a family B of protective bars. -/
structure Wall (G : SimpleGraph V) (D : Set V) (d : Corners V)
    (B : I → Set V) (X Y : Set V) : Prop where
  first : d.W ≠ []
  second : d.N ≠ []
  right : Thread G D (nodes d.rim) d.b d.c X
  left : Thread G D (nodes d.rim) d.r d.a Y
  dis : Disjoint X Y
  inside : ∀ i, B i ⊆ D
  guard : ∀ i, ∃ a ∈ nodes d.W ∪ nodes d.N, ∃ b ∈ nodes d.W ∪ nodes d.N,
    ∃ P, Line G a b P ∧ B i = nodes P
  offX : ∀ i, Disjoint (B i) X
  offY : ∀ i, Disjoint (B i) Y

namespace Wall
variable (w : Wall G D d B X Y)
include w

lemma arms : Buffers G B := by
  intro i
  obtain ⟨_,_,_,_,_,p,e⟩ := w.guard i
  rw [e]
  exact p.conn

lemma meets (i : I) : (B i ∩ (nodes d.W ∪ nodes d.N)).Nonempty := by
  obtain ⟨a,ha,_,_,_,p,e⟩ := w.guard i
  rw [e]
  exact ⟨a,p.start,ha⟩

lemma hit (rim : nodes d.rim ⊆ K) (i : I) : (B i ∩ K).Nonempty := by
  obtain ⟨a,ha,m⟩ := w.meets i
  rw [d.rim_nodes] at rim
  exact ⟨a,ha,rim (.inr m)⟩

lemma full (rim : nodes d.rim ⊆ K) (i : I) : B i ⊆ expand G (D \ K) (B i ∩ K) := by
  obtain ⟨a,ha,b,hb,_,p,e⟩ := w.guard i
  rw [d.rim_nodes] at rim
  have sub := w.inside i
  rw [e] at sub ⊢
  exact line_expand p sub (rim (.inr ha)) (rim (.inr hb))

lemma seeds (rim : nodes d.rim ⊆ K) :
    Seeds (torso G (D \ K)) K d (⋃ i, B i ∩ K) (X ∩ K) (Y ∩ K) := by
  refine ⟨w.first,w.second,thread_proj w.right rim,thread_proj w.left rim,
    w.dis.mono inter_subset_left inter_subset_left,
    Set.iUnion_subset (fun _ => inter_subset_right),?_,?_,?_⟩
  · exact Set.disjoint_iUnion_left.mpr (fun i => (w.offX i).mono inter_subset_left inter_subset_left)
  · exact Set.disjoint_iUnion_left.mpr (fun i => (w.offY i).mono inter_subset_left inter_subset_left)
  intro v m
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp m
  obtain ⟨a,ha,t⟩ := w.meets i
  have c := project (w.inside i) (w.arms i) (w.hit rim i)
  rw [d.rim_nodes] at rim
  exact ⟨a,t,Via.along c (Set.subset_iUnion (fun j => B j ∩ K) i) hi ⟨ha,rim (.inr t)⟩⟩

end Wall

#print axioms thread_proj
#print axioms Wall
#print axioms Wall.arms
#print axioms Wall.meets
#print axioms Wall.hit
#print axioms Wall.full
#print axioms Wall.seeds
end GNRS.Strip
