import Proofs.Combinatorics.GNRSStripCollars

/-!
# Attaching one family of radial paths to a marked belt

The matching of the two banks can have either orientation.
A bar occupies its assigned leg in the relevant sectors of this
channel. Reversal of the other bank makes no difference here.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {B : List V}

namespace Approach

/-- Normalize the cyclic order to begin with the indicated bank
in its transaction order. -/
lemma read_order (A : List V)
    (rot : (U.wheel c).rim ~r (Channel.read rev A ++ B)) :
    nodes A ⊆ nodes (U.wheel c).rim ∧
      ∃ Q, nodes B = nodes Q ∧ Clear s.P Set.univ (A ++ Q) := by
  have sub : nodes A ⊆ nodes (U.wheel c).rim := by
    rw [← Channel.nodes_read rev A]
    exact fun _ m => rot.mem_iff.mpr (List.mem_append_left _ m)
  refine ⟨sub,?_⟩
  have h := s.clear.rotated rot
  cases rev
  · exact ⟨B,rfl,h⟩
  change Clear s.P Set.univ (A.reverse ++ B) at h
  have x := h.reverse
  rw [List.reverse_append,List.reverse_reverse] at x
  exact ⟨B.reverse,nodes_reverse.symm,x.rotate⟩

theorem attach (s : Survey U S K a c) (m : Marks M R) (e : Bool)
    (sorted : Channel.Sorted o f rev)
    (assign : U.Assigned c f rev (m.pin e) (m.block e))
    (rot : (U.wheel c).rim ~r (Channel.read rev (arc (m.block e) 0 w) ++ B))
    (opp : nodes (arc (m.block (!e)) 0 w) ∩ K ⊆ nodes B)
    (legs : ∀ j : Fin w, nodes (U.leg a c (f j)) ⊆ nodes (m.bar j.val))
    (only : U.band (a+1) (c-(a+1)) ∩ R ⊆ nodes (U.wheel c).rim)
    (on : ∀ t, a < t → t < c → ∀ l r (j : Fin w),
      sector (U.wheel t) o (f l) (f r) ∩ nodes (m.bar j.val) ⊆ nodes (U.leg a c (f j))) :
    ∃ B, Approach s m e o f rev B := by
  obtain ⟨list,Q,eq,order⟩ := read_order (s := s) _ rot
  rw [eq] at opp
  refine ⟨Q,sorted,assign.eq,order,list,opp,legs,only,?_⟩
  intro t lo hi l r j x m
  rw [← U.leg_rim s.pos lo.le hi s.size]
  refine ⟨on t lo hi l r j m,?_⟩
  obtain ⟨k,_,h⟩ := m.1
  exact (U.wheel t).sub k h

/-- Inclusion and exclusion of a sector at an interior level. -/
lemma sector_band (lo : a < t) (hi : t < c) (l r : Fin n) :
    sector (U.wheel t) o l r ⊆ U.band a (c-a) := by
  rintro x ⟨k,_,h⟩
  exact .inl ⟨t,lo.le,by omega,(U.wheel t).sub k h⟩

lemma sector_off (s : Survey U S K a c) (lo : a < t) (hi : t < c)
    {l r j : Fin n} (out : j ∉ spread o l r) :
    Disjoint (sector (U.wheel t) o l r) (nodes (U.leg a c j)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨k,m,b⟩ h
  have ne : k ≠ j := by rintro rfl; contradiction
  apply Set.disjoint_left.mp ((U.wheel t).apart k j ne) b
  apply U.run_sub (by omega) (hi.trans_le s.size)
  rw [← U.leg_rim s.pos lo.le hi s.size]
  exact ⟨h,(U.wheel t).sub k b⟩

lemma trace_on {E W : Set V} {x y : V} {A B L : List V}
    (v : Channel.Trace G E W x y A B L) :
    nodes A ⊆ nodes L ∧ nodes B ⊆ nodes L ∧ nodes L ∩ E ⊆ nodes A ∪ nodes B := by
  have sub : nodes A.reverse ⊆ nodes L := fun _ m => v.upper.sublist.subset m
  rw [nodes_reverse] at sub
  exact ⟨sub,fun _ m => v.lower.sublist.subset m,v.on_band.le⟩

#print axioms read_order
#print axioms attach
#print axioms sector_band
#print axioms sector_off
#print axioms trace_on
end Approach
end GNRS.Strip
