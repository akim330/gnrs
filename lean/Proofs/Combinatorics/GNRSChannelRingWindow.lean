import Proofs.Combinatorics.GNRSChannelRingFlank

/-!
# Reserving columns from a single old sector

Consecutive columns strictly inside the narrowest crossing
survive every new wheel. They may be used as the entire radial
system of the new channel.
-/

namespace GNRS.Flat.Channel.Fan
open SimpleGraph Set Disc List Tiles

variable {V : Type*} {G : SimpleGraph V} {n D a d r s k l : ℕ}
  {o : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {S L R : Set V} {C : List V}

variable (h : U.Fan o a d x y)
  (lo : offset o (x 0) < l) (hi : l+k ≤ offset o (y 0))

/-- The original column at a selected window position. -/
def pick (o : Fin n) (l : ℕ) (i : Fin k) := spin o (l+i.val)

theorem pick_offset (end' : l+k ≤ n) (i : Fin k) :
    offset o (pick o l i) = l+i.val :=
  spin_inj o (offset_lt _ _) (by omega) (spin_offset _ _)

theorem pick_inj (end' : l+k ≤ n) : Function.Injective (pick (k := k) o l) := by
  intro i j e
  have eq := congrArg (offset o) e
  rw [pick_offset end',pick_offset end'] at eq
  exact Fin.ext (Nat.add_left_cancel eq)

include lo hi in
theorem pick_inside (i : Fin k) :
    offset o (x 0) < offset o (pick o l i) ∧ offset o (pick o l i) < offset o (y 0) := by
  rw [pick_offset (hi.trans (offset_lt _ _).le)]
  omega

/-- Use an arbitrary consecutive window. Its radial paths and
wheel blocks are precisely the corresponding original lists. -/
def window (h : U.Fan o a d x y)
    (A : Rails (tile G S C) S L R d (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y))
    (paths : ∀ r ≤ d, U.Arch o a r (x r) (y r) (A.path r))
    (sub : U.sector o a d (x d) (y d) ⊆ S)
    (seams : L ∪ R ⊆ nodes (U.wheel a).rim)
    (hk : 4 ≤ k) (lo : offset o (x 0) < l) (hi : l+k ≤ offset o (y 0)) : A.Window k where
  count := hk
  block r i := (U.wheel (a+r)).block (pick o l i)
  start r i := U.start (a+r) (pick o l i)
  stop r i := U.stop (a+r) (pick o l i)
  mid r i := U.mid (a+r) (pick o l i)
  ne r _ i := List.ne_nil_of_mem ((U.wheel (a+r)).line (pick o l i)).start
  portion r hr := by
    have e := (U.wheel (a+r)).run_list o l k
    obtain ⟨m,t⟩ := h.incl (Nat.zero_le r) hr
    rw [show (finRange k).flatMap (fun i => (U.wheel (a+r)).block (pick o l i)) =
      (U.wheel (a+r)).run o l (l+k) from e]
    exact ((U.wheel _).run_inside o (by omega) (by omega) (by omega)).trans
      (paths r hr).full
  first r hr i := U.first (a+r) (by have := h.room; omega) _
  last r hr i := U.last (a+r) (by have := h.room; omega) _
  path r hr i := by
    obtain ⟨low,high⟩ := pick_inside lo hi i
    have p := U.path (a+r) (by have := h.room; omega) (pick o l i)
    have inside := (h.radial_sub hr low high).trans sub
    exact ⟨p.first,p.last,p.chain.imp_of_mem_imp
      (fun _ _ m t e => .inl ⟨e,inside m,inside t⟩),p.nd⟩
  interior r hr i := by
    obtain ⟨low,high⟩ := pick_inside lo hi i
    intro z m
    refine ⟨sub (h.radial_sub hr low high ?_),fun t => ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
    have := h.room
    exact Set.disjoint_left.mp (U.clear (a+r) (by omega) _ a (by omega)) m (seams t)
  clear r hr i s hs :=
    h.clear hr hs (pick_inside lo hi i).1 (pick_inside lo hi i).2 (paths s hs)
  disjoint r hr s hs i j ne := by
    have := h.room
    apply U.disjoint (a+r) (by omega) (a+s) (by omega)
    exact ne.imp (fun m => by omega)
      (fun m => (pick_inj (hi.trans (offset_lt _ _).le)).ne m)

#print axioms pick_offset
#print axioms pick_inj
#print axioms pick_inside
#print axioms window

end GNRS.Flat.Channel.Fan
