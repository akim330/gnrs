import Proofs.Combinatorics.GNRSChannelRingBoundaries
import Proofs.Combinatorics.GNRSChannelRingGuard

/-!
# Protecting the window in the first tile

One ordinary old column anchors both sides. Its first block is
kept by the index-zero rail. Its part from level d onward misses
all earlier rails and reaches the upper boundary, staying clear
of both seams. No chordless or induced-cycle assumption is used.
-/

namespace GNRS.Flat.Channel.Fan
open SimpleGraph Set Disc List Tiles

variable {V : Type*} {G : SimpleGraph V} {n D a b d l k r s : ℕ}
  {o j : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {S L R X Y : Set V} {C P : List V}

variable (h : U.Fan o a d x y)
include h

theorem below (rs : r < s) (sb : a+s ≤ b) (bd : b ≤ D)
    (p : U.Arch o a r (x r) (y r) P) (rd : r ≤ d) :
    Disjoint (U.privatePath (a+s) b j) (nodes P) := by
  apply Set.disjoint_left.mpr
  intro z u m
  obtain ⟨t,tr,i,_,_,v,_⟩ := p.locate h.pos (h.depth rd) (h.order rd) m
  have at' : z ∈ U.column a (a+s) i := by
    rcases v with w|⟨pos,k⟩
    · exact ⟨a+t,by omega,by omega,.inl w⟩
    exact ⟨a+t-1,by omega,by omega,.inr k⟩
  have ap := h.pos
  exact Set.disjoint_left.mp (U.column_before (q := b-(a+s)) (by omega) i)
    at' (U.private_band (by omega) sb bd j u)

omit h in
/-- All column sets used here lie strictly between the spare
flanks of the cut. The clipping operation needs to retain these
sets only up to the final gate of the old upper wheel. -/
theorem sector_sub (ab : a+d < b)
    (keep : ∀ i, offset o (x d) ≤ offset o i → offset o i ≤ offset o (y d) →
      U.privatePath a b i ⊆ S) : U.sector o a d (x d) (y d) ⊆ S := by
  intro z hz
  obtain ⟨j,l,u,h⟩ := sector_column ab hz
  exact keep j l u (.inr h)

/-- Supply both contacts from an old column strictly inside the
narrowest opening. Its index need not be in the chosen window. -/
theorem guard (A : Rails (tile G S C) S L R d (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y))
    (paths : ∀ r ≤ d, U.Arch o a r (x r) (y r) (A.path r))
    (sub : U.sector o a d (x d) (y d) ⊆ S)
    (seams : L ∪ R ⊆ nodes (U.wheel a).rim)
    (hk : 4 ≤ k) (lo : offset o (x 0) < l) (hi : l+k ≤ offset o (y 0))
    (low : X ⊆ U.sector o a 0 (x 0) (y 0))
    (high : Disjoint (U.sector o a d (x d) (y d)) Y)
    (pos : 0 < d) (ab : a+d < b) (bd : b ≤ D)
    (left : offset o (x 0) < offset o j) (right : offset o j < offset o (y 0))
    (keep : U.privatePath a b j ⊆ S)
    (first : U.stop (a-1) j ∈ X) (last : U.stop (b-1) j ∈ Y) :
    Guard (Fan.window lo hi h A paths sub seams hk lo hi) X Y := by
  have ap := h.pos
  refine ⟨fun i p t => h.shores p t (paths i t) low high,?_,?_,?_⟩
  · intro i id v
    obtain ⟨p,q⟩ := pick_inside lo hi v
    refine Set.disjoint_union_right.mpr ⟨(U.clear (a+i) (by omega) _ a (by omega)).mono_right
      (low.trans sector_rim),high.mono_left ?_⟩
    intro z m
    exact h.radial_sub id p q (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  · exact ⟨_,first,h.central (Nat.zero_le d) (paths 0 (Nat.zero_le _)) left right
      (U.stop_block ap (by omega) j)⟩
  let E := U.privatePath (a+d) b j
  have inside : E ⊆ S := by
    rintro z (eq|⟨r,s,u,m⟩)
    · exact keep (.inl eq)
    exact keep (.inr ⟨r,by omega,u,m⟩)
  have off : Disjoint E (nodes (U.wheel a).rim) := by
    apply Set.disjoint_left.mpr
    rintro z (rfl|⟨r,l,u,m|m⟩) t
    · exact Set.disjoint_left.mp (U.apart b bd a (by omega) (by omega))
        (U.stop_rim (by omega) bd j) t
    · exact Set.disjoint_left.mp (U.apart r (by omega) a (by omega) (by omega))
        ((U.wheel _).sub _ m) t
    exact Set.disjoint_left.mp (U.clear r (by omega) j a (by omega)) m t
  have conn : ((tile G S C).induce E).Connected :=
    (U.private_conn ab bd j).mono (fun u v e => .inl ⟨e,inside u.property,inside v.property⟩)
  have u := U.stop_block (show 1 ≤ a+d by omega) (by omega) j
  exact ⟨E,fun _ m => ⟨inside m,fun t => Set.disjoint_left.mp off m (seams t)⟩,conn,
    ⟨_,.inr ⟨_,le_rfl,ab,.inl u⟩,h.central le_rfl (paths d le_rfl) left right u⟩,
    ⟨_,last,.inl rfl⟩,fun i t => h.below t ab.le bd (paths i t.le) t.le⟩

#print axioms below
#print axioms sector_sub
#print axioms guard
end GNRS.Flat.Channel.Fan
