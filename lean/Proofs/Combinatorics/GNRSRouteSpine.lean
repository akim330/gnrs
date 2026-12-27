import Proofs.Combinatorics.GNRSRouteTap

/-!
# A minimal core is a path with specified ends

Trim the old hooks to their first contacts while avoiding both
new ones. Any simple path between the two resulting contact points
already covers the core, since otherwise one can shrink the core
in the very same reserve.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

/-- An old hook avoiding F, with only its terminal on the core. -/
structure Leg (H : SimpleGraph V) (f : Fin n → V) (W : Box V)
    (F : Set V) (a : Fin n) (x : V) (A : Set V) : Prop where
  src : f a ∈ A
  endpt : x ∈ A
  contact : x ∈ W.core
  conn : (H.induce A).Connected
  sub : A ⊆ W.body
  clear : Disjoint A F
  unique : ∀ z ∈ A, z ∈ W.core → z = x

lemma Avoids.leg (h : Avoids H f M U F) (hp : p ∈ M) (ha : a ∈ p) :
    ∃ x A, Leg H f (U p) F a x A := by
  obtain ⟨v,hv,c⟩ := h _ hp _ ha
  obtain ⟨P,l,s⟩ := c.symm.line
  obtain ⟨x,hx,t,d⟩ := last_target (S := {f a}) (s := f a) rfl l.last l.chain l.nd
    ⟨v,l.start,hv⟩
  have e : t.tip = f a := t.source
  exact ⟨x,nodes t.path,(congrArg (fun z => z ∈ nodes t.path) e).mp t.line.finish,
    t.line.start,hx,t.line.conn,fun _ k => (s (d k)).1,
    Set.disjoint_left.mpr (fun _ k => (s (d k)).2),fun _ k => t.clean _ k⟩

lemma Hot.apart (h : Hot G I f U p) (m : Matching M) (s : Band G H I f)
    (hp : p ∈ M) (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b)
    (l : Leg H f (U p) F a x A) (r : Leg H f (U p) F b y B) : Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro z u v
  have left := s.off l.conn l.src
  have right := s.off r.conn r.src
  apply h.cross m hp ha hb ne
  exact via_sub s.sub ((Via.along (S := (U p).body \ I) l.conn
    (fun _ k => ⟨l.sub k,Set.disjoint_left.mp left k⟩) l.src u).trans
      (Via.along r.conn (fun _ k => ⟨r.sub k,Set.disjoint_left.mp right k⟩) v r.src))

lemma Tight.full (w : Tight G H f M U) (big : 4 ≤ M.card)
    (hp : p ∈ M) (s : C ⊆ (U p).core)
    (h : Carries G H f p ⟨(U p).body,C⟩) : (U p).core ⊆ C := by
  by_contra lose
  have u := (w.erase hp).add hp h ⟨s,lose⟩ (fun q hq =>
    w.apart _ hp _ (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1.symm)
  rw [Finset.insert_erase hp] at u
  exact w.obstruction hp big u w.crooked (.inl rfl)

/-- The two contacts can be chosen away from any forbidden set F
for which the old hooks remain available. -/
lemma Tight.spine (w : Tight G H f M U) (big : 4 ≤ M.card)
    (s : Band G H I f) (off : Avoids H f M U F) (hp : p ∈ M)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) :
    ∃ x y A B P, Leg H f (U p) F a x A ∧ Leg H f (U p) F b y B ∧ Disjoint A B ∧
      Line G x y P ∧ nodes P = (U p).core := by
  obtain ⟨x,A,l⟩ := off.leg hp ha
  obtain ⟨y,B,r⟩ := off.leg hp hb
  have sep := (w.hot w.crooked s _ hp).apart w.crooked.toMatching s hp ha hb ne l r
  obtain ⟨P,c,d⟩ := (Via.along (w.holds _ hp).conn Subset.rfl l.contact r.contact).line
  refine ⟨x,y,A,B,P,l,r,sep,c,Set.Subset.antisymm d (w.full big hp d ?_)⟩
  refine ⟨d.trans (w.holds _ hp).inside,c.conn,?_⟩
  intro i hi
  rw [w.crooked.toMatching.pair hp ha hb ne,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨x,c.start,Via.along l.conn l.sub l.src l.endpt⟩
  exact ⟨y,c.finish,Via.along r.conn r.sub r.src r.endpt⟩


#print axioms Leg
#print axioms Avoids.leg
#print axioms Hot.apart
#print axioms Tight.full
#print axioms Tight.spine

end GNRS.Route
