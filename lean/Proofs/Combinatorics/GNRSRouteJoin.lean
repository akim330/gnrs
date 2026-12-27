import Proofs.Combinatorics.GNRSRouteSpine
import Proofs.Combinatorics.GNRSBendReroute
import Proofs.Combinatorics.GNRSEarSegments

/-!
# Replacing a port using one spare route

Join an old leg and a spare route by a segment of the old middle.
The opposite contact lies beyond the kept segment because the old
leg to it avoids the spare route.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

def join (A C L : Set V) : Box V := ⟨C ∪ A ∪ L,C⟩

namespace Tap

lemma carry (l : Leg H f (U p) F a x A) (g : Tap H f M U p u z L)
    (c : (G.induce C).Connected) (hx : x ∈ C) (hz : z ∈ C) :
    Carries G H f {a,u} (join A C L) := by
  refine ⟨fun _ k => .inl (.inl k),c,?_⟩
  intro i hi
  rw [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨_,hx,Via.along l.conn (fun _ k => .inl (.inr k)) l.src l.endpt⟩
  exact ⟨_,hz,Via.along g.conn (fun _ k => .inr k) g.start g.hit⟩

lemma away (g : Tap H f M U p u z L) (w : Packing G H f M U)
    (l : Leg H f (U p) F a x A) (c : C ⊆ (U p).core) :
    ∀ q ∈ M.erase p, Disjoint (join A C L).body (U q).body := by
  intro q hq
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
  apply Set.disjoint_left.mpr
  intro i hi k
  apply Set.disjoint_left.mp (w.apart q m p g.member ne) k
  rcases hi with (hc|ha)|hl
  · exact (w.holds _ g.member).inside (c hc)
  · exact l.sub ha
  rw [g.only q m i hl k]
  exact (w.holds _ g.member).inside g.place

/-- The old opposite target would witness a strict loss. Thus a
single substitution never preserves crookedness at a minimum. -/
theorem fails (g : Tap H f M U p u z L)
    (w : Tight G H f M U) (big : 4 ≤ M.card) (s : Band G H I f)
    (avoid : Avoids H f M U F) (inF : L ⊆ F) (ha : a ∈ p) :
    ¬Crooked (insert {a,u} (M.erase p)) := by
  intro good
  have hp := g.member
  obtain ⟨b,hb,ne⟩ := w.crooked.other hp ha
  obtain ⟨x,y,A,B,P,l,r,_,line,eq⟩ := w.spine big s avoid hp ha hb ne
  have hz : z ∈ nodes P := eq.symm ▸ g.place
  obtain ⟨K,D,seg,_,_,zd,yd⟩ := Ear.single_cut line hz
  have inc : K ⊆ (U p).core := eq ▸ seg.sub
  have sm : K ⊂ (U p).core := by
    refine ⟨inc,fun t => ?_⟩
    have yz : y = z := seg.small ⟨t r.contact,yd⟩ ⟨seg.contact,zd⟩
    exact Set.disjoint_left.mp r.clear r.endpt (yz.symm ▸ inF g.hit)
  have added := (w.erase hp).add hp (g.carry l seg.conn seg.start seg.contact)
    sm (g.away w.toPacking l inc)
  exact w.obstruction hp big added good (.inl (hit_card hp g.unused a))


#print axioms GNRS.Route.join
#print axioms carry
#print axioms away
#print axioms fails

end Tap
end GNRS.Route
