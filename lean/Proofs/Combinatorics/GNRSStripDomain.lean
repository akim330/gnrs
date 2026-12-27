import Proofs.Combinatorics.GNRSStripBlocks

/-!
# Local domains after screening jumps

Discard the deleted vertices and all marks outside the first buffer.
Take only components that reach a retained mark. These domains are
disjoint for different screened windows, even though many unmarked
vertices of the host graph need not belong to any window. A connected
set in one domain touching only its core marks cannot send an edge
outside that domain.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set

variable {V ι : Type*} {G : SimpleGraph V} {T S Z X Y U A : Set V}
    {i j : ι} {x y : V} {W : Windows T ι} {F : Layers T ι 2}

/-- A jump may be trimmed from any connected set joining two
different parts of its marked vertices. -/
lemma no_jump (h : W.Isolated G Z i) (off : Disjoint U Z)
    (conn : (G.induce U).Connected) (first : (U ∩ X).Nonempty)
    (last : (U ∩ Y).Nonempty) (near : X ⊆ W.core i)
    (far : Disjoint Y (W.box i)) (mark : Y ⊆ T) (cover : U ∩ T ⊆ X ∪ Y) : False := by
  have sep := far.symm.mono_left (near.trans (W.inside i))
  obtain ⟨a,ha,b,hb,K,sub,k⟩ := Ear.thread_between (Subset.rfl : U ⊆ U) conn
    first last sep (near.trans (W.marked i)) mark cover
  exact h.2 ⟨near ha,mark hb,Set.disjoint_left.mp far hb,k.conn,k.left,k.right,k.ends⟩
    (off.mono_left sub)

/-- The local domain is taken in the actual residual society S \ Z.
Only marked vertices of the first buffer may be visited. -/
def domain (G : SimpleGraph V) (S Z : Set V) (F : Layers T ι 2) (i : ι) : Set V :=
  bank G ((S \ Z) ∩ {v | v ∈ T → v ∈ F.zone 1 i}) (F.zone 1 i)

lemma domain_sub (G : SimpleGraph V) (S Z : Set V) (F : Layers T ι 2) (i : ι) :
    domain G S Z F i ⊆ S \ Z :=
  (bank_sub _ _ _).trans inter_subset_left

lemma domain_mark (h : x ∈ domain G S Z F i) (m : x ∈ T) : x ∈ F.zone 1 i :=
  (bank_sub _ _ _ h).2 m

lemma domain_of_mem (h : F.Clean G Z i) (hx : x ∈ S) (m : x ∈ F.zone 1 i) :
    x ∈ domain G S Z F i := by
  have free := Set.disjoint_left.mp h.clear (F.mono (by decide : 1 ≤ 2) le_rfl i m)
  exact ⟨x,m,Via.refl _ ⟨⟨hx,free⟩,fun _ => m⟩⟩

/-- Any connected part of the collar, avoiding deletions and
meeting a retained mark, remains wholly in the local domain. -/
lemma domain_of_connected (sub : A ⊆ S \ Z) (inside : A ∩ T ⊆ F.zone 1 i)
    (conn : (G.induce A).Connected) (hit : (A ∩ F.zone 1 i).Nonempty) :
    A ⊆ domain G S Z F i := by
  obtain ⟨a,ha,m⟩ := hit
  exact fun _ h => ⟨a,m,Via.along conn (fun v u => ⟨sub u,fun t => inside ⟨u,t⟩⟩) h ha⟩

lemma domain_disjoint (h : F.Clean G Z i) (ne : i ≠ j) :
    Disjoint (domain G S Z F i) (domain G S Z F j) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,hx,P,ps,pc,pv,px⟩ ⟨y,hy,Q,qs,qc,qv,qy⟩
  have conn : (G.induce (P ∪ Q)).Connected :=
    induce_union_connected pc.preconnected qc.preconnected ⟨v,pv,qv⟩
  have off : Disjoint (P ∪ Q) Z := by
    apply Set.disjoint_left.mpr
    rintro _ (m|m)
    · exact (ps m).1.2
    exact (qs m).1.2
  have far := (F.apart i j ne).symm.mono_left (F.mono (by decide : 1 ≤ 2) le_rfl j)
  apply no_jump (h.guard 1 (by decide)) off conn
    ⟨x,.inl px,hx⟩ ⟨y,.inr qy,hy⟩ (Subset.rfl : F.zone 1 i ⊆ _) far
    ((F.mono (by decide : 1 ≤ 2) le_rfl j).trans (F.marked j))
  rintro v ⟨m|m,t⟩
  · exact .inl ((ps m).2 t)
  exact .inr ((qs m).2 t)

lemma domain_closed (h : F.Clean G Z i) (sub : A ⊆ domain G S Z F i)
    (conn : (G.induce A).Connected) (hit : (A ∩ F.zone 0 i).Nonempty)
    (core : A ∩ T ⊆ F.zone 0 i)
    (hx : x ∈ A) (hy : y ∈ S \ Z) (e : G.Adj x y) : y ∈ domain G S Z F i := by
  refine bank_closed (sub hx) ⟨hy,?_⟩ e
  intro m
  by_contra outside
  have off : Disjoint (insert y A) Z := by
    apply Set.disjoint_left.mpr
    rintro _ (rfl|v)
    · exact hy.2
    exact (domain_sub _ _ _ _ _ (sub v)).2
  obtain ⟨a,ha,ca⟩ := hit
  have far : Disjoint {y} (F.zone 1 i) := Set.disjoint_singleton_left.mpr outside
  apply no_jump (h.guard 0 (by decide)) off (insert_connected conn hx e.symm)
    ⟨a,.inr ha,ca⟩ ⟨y,.inl rfl,rfl⟩ (Subset.rfl : F.zone 0 i ⊆ _) far
    (singleton_subset_iff.mpr m)
  rintro _ ⟨(rfl|v),k⟩
  · exact .inr rfl
  exact .inl (core ⟨v,k⟩)

#print axioms no_jump
#print axioms domain
#print axioms domain_sub
#print axioms domain_mark
#print axioms domain_of_mem
#print axioms domain_of_connected
#print axioms domain_disjoint
#print axioms domain_closed
end GNRS.Strip
