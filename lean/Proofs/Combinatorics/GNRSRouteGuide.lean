import Proofs.Combinatorics.GNRSRouteRooted

/-!
# Choosing the graph for rerouting

Keep all edges in the layer region. From each assigned point of
the original rim keep just its own connected path to the gate
and one chosen edge into the layer region. Extra chords, even
between two private paths, cannot change the order of the gates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {m n d k : ℕ} {G H : SimpleGraph V} {I J A B C S : Set V}
  {f : Fin n → V} {g : Fin m → V} {i j : Fin m} {x y z : V}

/-- The private portions of the spokes run outside J. The single
edge from g i ends at step i inside J. The portion after that
edge need not be specified until the layers are chosen. -/
structure Guide (G : SimpleGraph V) (I J : Set V) (f : Fin n → V) (g : Fin m → V) where
  track : Fin m → Set V
  port : Fin m → Fin n
  step : Fin m → V
  mono : StrictMono port
  away : ∀ i, f i ∉ J
  free : ∀ i, track i ⊆ (I ∪ J)ᶜ
  dis : ∀ i j, i ≠ j → Disjoint (track i) (track j)
  conn : ∀ i, (G.induce (track i)).Connected
  pin : ∀ i, g i ∈ track i
  foot : ∀ i, f (port i) ∈ track i
  single : ∀ i j, f j ∈ track i → port i = j
  enter : ∀ i, step i ∈ J \ I
  edge : ∀ i, G.Adj (g i) (step i)

namespace Guide
variable (u : Guide G I J f g)

/-- Only the selected edges may cross the boundary of J. -/
def graph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ J \ I ∧ y ∈ J \ I ∨
    (∃ i, x ∈ u.track i ∧ y ∈ u.track i) ∨
    (∃ i, x = g i ∧ y = u.step i) ∨ ∃ i, y = g i ∧ x = u.step i)
  symm := by
    constructor
    rintro x y ⟨e,h|⟨i,h,k⟩|m|m⟩
    · exact ⟨e.symm,.inl h.symm⟩
    · exact ⟨e.symm,.inr (.inl ⟨i,k,h⟩)⟩
    · exact ⟨e.symm,.inr (.inr (.inr m))⟩
    exact ⟨e.symm,.inr (.inr (.inl m))⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma sub : u.graph ≤ G := fun _ _ e => e.1

lemma off (h : u.graph.Adj x y) : x ∉ I := by
  rcases h.2 with h|⟨i,h,_⟩|⟨i,rfl,_⟩|⟨i,_,rfl⟩
  · exact h.1.2
  · exact fun m => u.free i h (.inl m)
  · exact fun m => u.free i (u.pin i) (.inl m)
  exact (u.enter i).2

lemma unique (a : x ∈ u.track i) (b : x ∈ u.track j) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (u.dis _ _ ne) a b

include u in
lemma border (i) : g i ∉ J := fun h => u.free _ (u.pin i) (.inr h)

lemma cut (a : x ∉ J) (b : y ∈ J) (e : u.graph.Adj x y) :
    ∃ i, x = g i ∧ y = u.step i := by
  rcases e.2 with h|⟨i,_,m⟩|h|⟨i,_,rfl⟩
  · exact (a h.1.1).elim
  · exact (u.free _ m (.inr b)).elim
  · exact h
  exact (a (u.enter i).1).elim

lemma stay (a : x ∈ u.track i) (b : y ∉ J) (e : u.graph.Adj x y) :
    y ∈ u.track i := by
  rcases e.2 with h|⟨j,t,m⟩|⟨j,_,rfl⟩|⟨j,_,rfl⟩
  · exact (b h.2.1).elim
  · rwa [u.unique a t]
  · exact (b (u.enter j).1).elim
  exact (u.free _ a (.inr (u.enter j).1)).elim

lemma trace (a : Via u.graph Jᶜ (g i) y) : y ∈ u.track i := by
  obtain ⟨A,s,c,m,v⟩ := a
  exact propagate (P := fun z => z ∈ u.track i) c m (u.pin i)
    (fun _ _ _ h e k => u.stay k (s h) e) v

def gates : Gates u.graph f J g where
  distinct := fun i j e => u.unique (u.pin i) (e.symm ▸ u.pin j)
  port := u.port
  one := u.mono.injective
  order := by simp only [Between,u.mono.lt_iff_lt]; exact fun _ _ _ h => h
  outside := u.away
  border := u.border
  next := u.step
  cut := fun _ _ => u.cut
  apart := fun _ _ h => u.unique (u.trace h) (u.pin _)
  outer := fun _ _ h => u.single _ _ (u.trace h)

lemma inner (a : A ⊆ J \ I) (c : (G.induce A).Connected) : (u.graph.induce A).Connected :=
  c.mono (fun x y e => ⟨e,.inl ⟨a x.property,a y.property⟩⟩)

lemma spoke (a : A ⊆ J \ I) (c : (G.induce A).Connected) (m : u.step i ∈ A) :
    (u.graph.induce (u.track i ∪ A)).Connected := by
  have r : (u.graph.induce (u.track i)).Connected :=
    (u.conn i).mono (fun x y e => ⟨e,.inr (.inl ⟨i,x.property,y.property⟩)⟩)
  have e : u.graph.Adj (g i) (u.step i) := ⟨u.edge i,.inr (.inr (.inl ⟨i,rfl,rfl⟩))⟩
  exact connected_induce_union r.preconnected (u.inner a c).preconnected (u.pin i) m e

lemma separate (a : A ⊆ J \ I) (b : B ⊆ J \ I) (ne : i ≠ j) (h : Disjoint A B) :
    Disjoint (u.track i ∪ A) (u.track j ∪ B) := by
  apply Set.disjoint_left.mpr
  rintro x (p|p) (q|q)
  · exact Set.disjoint_left.mp (u.dis i j ne) p q
  · exact u.free _ p (.inr (b q).1)
  · exact u.free _ q (.inr (a p).1)
  exact Set.disjoint_left.mp h p q

#print axioms graph
#print axioms sub
#print axioms off
#print axioms unique
#print axioms border
#print axioms cut
#print axioms stay
#print axioms trace
#print axioms gates
#print axioms inner
#print axioms spoke
#print axioms separate

end Guide
#print axioms Guide
end GNRS.Route
