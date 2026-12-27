import Proofs.Combinatorics.GNRSRouteRooted

/-!
# A rerouting obstruction for one cross

A crooked transaction of order two admits a single-end substitution
at any fresh port. Otherwise the two ends of the target chord require
two distinct other chords as brackets, but just one remains. This
avoids the deletion step needed for bigger transactions, and gives
the separator needed to root a local strip cross at prescribed gates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Bend Route Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M N : Family n} {U W : Boxes V n} {p : Chord n}
  {I L F : Set V} {u : Fin n} {z : V}

lemma substitute (h : Crooked M) (size : M.card = 2) (hp : p ∈ M)
    (free : ¬ Marked M u) : ∃ a ∈ p, Crooked (insert {a,u} (M.erase p)) := by
  by_contra! fail
  have bad : Fails M p u := fail
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp (h.two p hp)
  have ha : a ∈ p := by simp [eq]
  have hb : b ∈ p := by simp [eq]
  obtain ⟨c,d,left⟩ := bad.bracket h hp free ha
  obtain ⟨x,y,right⟩ := bad.bracket h hp free hb
  have count : (M.erase p).card ≤ 1 := by rw [Finset.card_erase_of_mem hp,size]
  exact bad.distinct h hp free ha hb ne left right
    (Finset.card_le_one.mp count {c,d} (Finset.mem_erase.mpr
      ⟨fun e => left.apart (e.symm ▸ ha),left.chord⟩) {x,y} (Finset.mem_erase.mpr
      ⟨fun e => right.apart (e.symm ▸ hb),right.chord⟩))

/-- Trimming is impossible at every positive order when the number
of chords stays unchanged. -/
lemma no_trim (h : Tight G H f M U) (hp : p ∈ M)
    (s : Trim G H f M U p N W) (c : Crooked N) (size : N.card = M.card) : False := by
  have le : lower N W ⊆ lower M U := by
    rintro A ⟨q,hq,m⟩
    obtain ⟨r,hr,t⟩ := s.sub q hq
    exact ⟨r,hr,m.trans t⟩
  obtain ⟨q,hq,sub⟩ := h.least _ ⟨N,W,c,size,s.toPacking,rfl⟩ le
    (show (U p).core ∈ lower M U from ⟨p,hp,Subset.rfl⟩)
  exact s.loss _ hq sub

lemma no_spare (w : Tight G H f M U) (two : M.card = 2)
    (g : Tap H f M U p u z L) (avoid : Avoids H f M U F) (inF : L ⊆ F) : False := by
  have hp := g.member
  obtain ⟨a,ha,move⟩ := substitute w.crooked two hp g.unused
  obtain ⟨b,hb,ab⟩ := w.crooked.other hp ha
  obtain ⟨x,A,l⟩ := avoid.leg hp ha
  obtain ⟨y,B,r⟩ := avoid.leg hp hb
  obtain ⟨P,line,s⟩ := (Via.along (w.holds p hp).conn Subset.rfl l.contact r.contact).line
  -- Any path between the old contacts must contain the new one.
  have meet : z ∈ nodes P := by
    by_contra out
    have old : Carries G H f p ⟨(U p).body,nodes P⟩ := by
      refine ⟨s.trans (w.holds _ hp).inside,line.conn,?_⟩
      intro i hi
      rw [w.crooked.pair hp ha hb ab,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨x,line.start,Via.along l.conn l.sub l.src l.endpt⟩
      exact ⟨y,line.finish,Via.along r.conn r.sub r.src r.endpt⟩
    have t := (w.erase hp).add hp old ⟨s,fun back => out (back g.place)⟩
      (fun q hq => w.apart _ hp _ (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1.symm)
    rw [Finset.insert_erase hp] at t
    exact no_trim w hp t w.crooked rfl
  obtain ⟨K,D,seg,_,_,zd,yd⟩ := Ear.single_cut line meet
  have proper : K ⊂ (U p).core := by
    refine ⟨seg.sub.trans s,fun back => ?_⟩
    have yz : y = z := seg.small ⟨back r.contact,yd⟩ ⟨seg.contact,zd⟩
    exact Set.disjoint_left.mp r.clear r.endpt (yz.symm ▸ inF g.hit)
  have trim := (w.erase hp).add hp (g.carry l seg.conn seg.start seg.contact)
    proper (g.away w.toPacking l proper.1)
  exact no_trim w hp trim move (hit_card hp g.unused a)

theorem cross_separator (w : Tight G H f M U) (two : M.card = 2)
    (s : Band G H I f) :
    ∃ X Y, Grid.Separation H X Y ∧ Set.range f ⊆ X ∧ targets M U ⊆ Y ∧
      (X ∩ Y).ncard ≤ 5 := by
  by_contra no
  have strong : Strong H (Set.range f) (targets M U) (2*M.card+2) := by
    intro X Y c a b
    have lt : ¬ (X ∩ Y).ncard ≤ 5 := fun h => no ⟨X,Y,c,a,b,h⟩
    omega
  obtain ⟨N,W,h,k,_,_,_,_,_,_,_,_,a,_,_,avoid⟩ := w.expose s (by omega) strong
  exact no_spare h (k.trans two) a avoid subset_union_left

#print axioms substitute
#print axioms no_trim
#print axioms no_spare
#print axioms cross_separator
end GNRS.Strip
