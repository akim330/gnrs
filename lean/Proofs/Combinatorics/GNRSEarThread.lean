import Proofs.Combinatorics.GNRSEarFence

/-!
# Trimming connections to two rim contacts

A thread is a private connected reserve described by actual endpoint
vertices. The transition lemma trims any connection between different
parts of the rim to a thread, retaining the old reserve as a container.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {S R A X Y D : Set V} {x y : V}
    {n : ℕ} {a b : Fin n} {f : Fin n → V}

/-- A connected reserve with exactly its prescribed two rim contacts. -/
structure Thread (G : SimpleGraph V) (S R : Set V) (x y : V) (A : Set V) : Prop where
  sub : A ⊆ S
  conn : (G.induce A).Connected
  left : x ∈ A
  right : y ∈ A
  first : x ∈ R
  last : y ∈ R
  ne : x ≠ y
  ends : ∀ z ∈ A, z ∈ R → z = x ∨ z = y

lemma Thread.symm (h : Thread G S R x y A) : Thread G S R y x A :=
  ⟨h.sub,h.conn,h.right,h.left,h.last,h.first,h.ne.symm,fun _ u v => (h.ends _ u v).symm⟩

lemma Thread.route (h : Thread G S (Set.range f) (f a) (f b) A)
    (inj : Function.Injective f) : Route G S f {a,b} A := by
  refine ⟨h.sub,h.conn,?_⟩
  intro i
  rw [Finset.mem_insert,Finset.mem_singleton]
  refine ⟨fun t => (h.ends _ t ⟨i,rfl⟩).imp (fun e => inj e) (fun e => inj e),?_⟩
  rintro (rfl|rfl)
  · exact h.left
  exact h.right

lemma Route.thread (h : Route G S f {a,b} A) (inj : Function.Injective f) (ab : a ≠ b) :
    Thread G S (Set.range f) (f a) (f b) A := by
  refine ⟨h.sub,h.conn,(h.ends a).mpr (by simp),(h.ends b).mpr (by simp),
    ⟨a,rfl⟩,⟨b,rfl⟩,fun e => ab (inj e),?_⟩
  rintro _ v ⟨i,rfl⟩
  have t := (h.ends i).mp v
  rw [Finset.mem_insert,Finset.mem_singleton] at t
  exact t.imp (congrArg f) (congrArg f)

lemma thread_of_link (s : A ⊆ S) (ax : x ∈ A) (ay : y ∈ A)
    (rx : x ∈ R) (ry : y ∈ R) (ne : x ≠ y) (l : Link G (A \ R) x y) :
    ∃ D ⊆ A, Thread G S R x y D := by
  obtain ⟨B,sub,c,by',u,bu,e⟩ := l.leg (show R \ {y} ⊆ R from sdiff_subset) ay
    (fun h => h.2 rfl)
  refine ⟨insert x B,insert_subset ax (sub.trans sdiff_subset),
    insert_subset (s ax) ((sub.trans sdiff_subset).trans s),insert_connected c bu e,
    .inl rfl,.inr by',rx,ry,ne,?_⟩
  rintro z (rfl|v) rz
  · exact .inl rfl
  exact .inr (by_contra fun n => (sub v).2 ⟨rz,n⟩)

lemma thread_between (s : A ⊆ S) (c : (G.induce A).Connected)
    (start : (A ∩ X).Nonempty) (stop : (A ∩ Y).Nonempty) (apart : Disjoint X Y)
    (left : X ⊆ R) (right : Y ⊆ R) (cover : A ∩ R ⊆ X ∪ Y) :
    ∃ u ∈ X, ∃ v ∈ Y, ∃ D ⊆ A, Thread G S R u v D := by
  obtain ⟨x,hx⟩ := start
  obtain ⟨y,hy⟩ := stop
  obtain ⟨u,⟨au,xu⟩,v,⟨av,yv⟩,link⟩ := transition c hx hy apart cover
  exact ⟨u,xu,v,yv,thread_of_link s au av (left xu) (right yv)
    (fun e => Set.disjoint_left.mp apart (e ▸ xu) yv) link⟩

lemma nodes_range (L : List V) : nodes L = Set.range L.get :=
  Set.ext fun _ => List.mem_iff_get

#print axioms Thread
#print axioms Thread.symm
#print axioms Thread.route
#print axioms Route.thread
#print axioms thread_of_link
#print axioms thread_between
#print axioms nodes_range
end GNRS.Ear
