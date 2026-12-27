import Proofs.Combinatorics.GNRSStripHorizontal

/-!
# Six vertical paths inside a retained window

At an interior column take the half-open track from height c−6
up to the active gate. It is nonempty and avoids the rim. Every
contact with one of the six horizontal layers is retained.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z I L Y : Set V}
    {p₀ w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {B : List V} {W : Blocks w q}

namespace Approach
variable (p : Approach s m e o f rev B)
include p


omit p in
lemma along_track (at' : 1 ≤ a) (lo : a ≤ t) (hi : t < c) (cd : c ≤ d)
    (j : Fin n) : U.stop (t-1) j ∈ U.track a c j := by
  rw [U.track_split lo hi.le,U.track_first hi]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (U.run_line (by omega) (hi.trans_le cd) j).start))

omit p in
lemma track_last (lo : 1 ≤ t) (hi : t < c) (cd : c ≤ d)
    (j : Fin n) : ∃ x ∈ U.track t c j, G.Adj (U.stop (c-1) j) x := by
  have ne := List.ne_nil_of_mem
    (along_track (U := U) lo le_rfl hi cd j)
  have eq := List.dropLast_append_getLast ne
  have chain := (U.leg_line lo hi.le cd j).chain
  rw [Channel.leg,← eq,List.append_assoc] at chain
  exact ⟨_,List.getLast_mem ne,(List.isChain_cons_cons.mp
    (show [_ , _].IsChain G.Adj from chain.right_of_append)).1.symm⟩

variable {j : Fin w} (quiet : M.Quiet W Z i) (l : W.near i < j) (r : j < W.far i)
include quiet l r

lemma column : nodes (U.leg (c-6) c (f j)) ⊆ M.area W i Z := by
  have := s.space
  have limits := W.limits _ l r
  exact (p.here (by omega) (by omega) j).trans (M.dom_cell W quiet limits.1 limits.2)

lemma path : nodes (U.track (c-6) c (f j)) ⊆ M.area W i Z := by
  intro x h
  exact p.column quiet l r (List.mem_append_left _ h)

lemma spoke (deep : Deep s (M.area W i Z) I) :
    nodes (U.track (c-6) c (f j)) ⊆ (M.area W i Z \ R) \ I := by
  have := s.space
  intro x h
  have u := (U.leg_band (a := c-6) (by omega) (by omega) s.size (f j))
    (List.mem_append_left _ (show x ∈ U.track (c-6) c (f j) from h))
  refine ⟨⟨p.path quiet l r h,?_⟩,Set.disjoint_left.mp deep.off u⟩
  intro m'
  have b : x ∈ U.band (a+1) (c-(a+1)) := by
    rcases u with ⟨t,l,h,m⟩|⟨t,l,h,k,m⟩
    · exact .inl ⟨t,by omega,by omega,m⟩
    exact .inr ⟨t,by omega,by omega,k,m⟩
  exact Set.disjoint_left.mp (U.column_rim s.size _) (U.track_sub (by omega) s.size _ h)
    (p.restrict ⟨b,m'⟩)

lemma track_conn :
    (Steiner.internal G (M.area W i Z) |>.induce (nodes (U.track (c-6) c (f j)))).Connected := by
  have := s.space
  have q := U.leg_line (a := c-6) (by omega) (by omega) s.size (f j)
  have ne := List.ne_nil_of_mem (along_track (U := U) (a := c-6)
    (by omega) le_rfl (by omega) s.size (f j))
  exact (chain_connected q.chain.left_of_append ne).mono
    fun x y e => ⟨e,p.path quiet l r x.property,p.path quiet l r y.property⟩

lemma inward :
    ∃ x ∈ U.track (c-6) c (f j),
      (Steiner.internal G (M.area W i Z)).Adj (m.pin e j.val) x := by
  have := s.space
  obtain ⟨x,h,a⟩ := track_last (U := U) (t := c-6) (by omega) (by omega) s.size (f j)
  rw [p.pin]
  exact ⟨x,h,a,p.column quiet l r (U.leg_line (by omega) (by omega) s.size _).finish,
    p.path quiet l r h⟩

omit quiet in
lemma meet_spoke (lo : c-6 ≤ t) (hi : t < c)
    (b : Shelf U t o (f (W.near i)) (f (W.far i)) L Y) :
    (L ∩ nodes (U.track (c-6) c (f j))).Nonempty := by
  have := s.space
  exact ⟨_,p.meets (by omega) hi b l r,
    along_track (by omega) lo hi s.size _⟩

#print axioms along_track
#print axioms track_last
#print axioms column
#print axioms path
#print axioms spoke
#print axioms track_conn
#print axioms inward
#print axioms meet_spoke
end Approach
end GNRS.Strip
