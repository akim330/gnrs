import Proofs.Combinatorics.GNRSChannelRingArch

/-!
# Expanding wheel intervals give disjoint paths

The later pair of flanks encloses the earlier pair strictly.
A point on both paths would lie in the same old base cell on
the same row. Its column rules out either later flank and its
row rules out the later crossing arc.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Strip

variable {V : Type*} {G : SimpleGraph V} {n D a d r s k : ℕ}
  {o : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {P Q : List V}

/-- The portion of the old band needed for a sector tile. Each
base cell includes its incoming radial interior, except at row a. -/
def sector (U : Channel G n D) (o : Fin n) (a d : ℕ) (l h : Fin n) : Set V :=
  {z | ∃ r ≤ d, ∃ j, offset o l ≤ offset o j ∧ offset o j ≤ offset o h ∧
    z ∈ U.base a j r}

/-- Successive pairs of flanks are farther apart on the chosen
linear reading of the original wheel. -/
structure Fan (U : Channel G n D) (o : Fin n) (a d : ℕ)
    (x y : ℕ → Fin n) : Prop where
  pos : 1 ≤ a
  room : a+d ≤ D
  gap : offset o (x 0) < offset o (y 0)
  left : ∀ i j, i < j → j ≤ d → offset o (x j) < offset o (x i)
  right : ∀ i j, i < j → j ≤ d → offset o (y i) < offset o (y j)

namespace Fan
variable (h : U.Fan o a d x y)
include h

theorem incl (rs : r ≤ s) (sd : s ≤ d) :
    offset o (x s) ≤ offset o (x r) ∧ offset o (y r) ≤ offset o (y s) := by
  rcases rs.eq_or_lt with rfl|lt
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨(h.left r s lt sd).le,(h.right r s lt sd).le⟩

theorem order (hr : r ≤ d) : offset o (x r) < offset o (y r) := by
  obtain ⟨a,b⟩ := h.incl (Nat.zero_le r) hr
  exact lt_of_le_of_lt a (h.gap.trans_le b)

theorem depth (hr : r ≤ d) : a+r ≤ D := (Nat.add_le_add_left hr a).trans h.room

theorem place (hr : r ≤ d) (p : U.Arch o a r (x r) (y r) P) :
    nodes P ⊆ U.sector o a d (x d) (y d) := by
  intro z hz
  obtain ⟨t,tr,i,l,u,m,_⟩ := p.locate h.pos (h.depth hr) (h.order hr) hz
  obtain ⟨min,max⟩ := h.incl hr le_rfl
  exact ⟨t,tr.trans hr,i,min.trans l,u.trans max,m⟩

theorem before (rs : r < s) (sd : s ≤ d)
    (p : U.Arch o a r (x r) (y r) P) (q : U.Arch o a s (x s) (y s) Q) :
    Disjoint (nodes P) (nodes Q) := by
  apply Set.disjoint_left.mpr
  intro z hz m
  have rd := rs.le.trans sd
  obtain ⟨t,tr,i,l,u,v,_⟩ := p.locate h.pos (h.depth rd) (h.order rd) hz
  obtain ⟨w,ws,j,_,_,e,ends⟩ := q.locate h.pos (h.depth sd) (h.order sd) m
  have eq : i = j ∧ t = w := by
    by_contra bad
    exact Set.disjoint_left.mp (U.base_dis (h.depth (tr.trans rd))
      (h.depth (ws.trans sd)) (by grind)) v e
  obtain ⟨rfl,rfl⟩ := eq
  rcases ends with rfl|rfl|⟨eq,_⟩
  · exact (h.left r s rs sd).not_ge l
  · exact (h.right r s rs sd).not_ge u
  omega

/-- Interiors of radial paths strictly between the initial flanks
are disjoint from all new rails, including their own level. -/
theorem clear (hr : r < d) (hs : s ≤ d) {i}
    (lo : offset o (x 0) < offset o i) (hi : offset o i < offset o (y 0))
    (q : U.Arch o a s (x s) (y s) Q) :
    Disjoint (nodes (U.mid (a+r) i)) (nodes Q) := by
  apply Set.disjoint_left.mpr
  intro z hz m
  have zbase : z ∈ U.base a i (r+1) := by rw [U.next_row]; exact .inr hz
  obtain ⟨w,ws,j,_,_,e,ends⟩ := q.locate h.pos (h.depth hs) (h.order hs) m
  have eq : i = j := by
    by_contra bad
    exact Set.disjoint_left.mp (U.base_dis (h.depth hr)
      (h.depth (ws.trans hs)) (.inl bad)) zbase e
  subst j
  obtain ⟨l,u⟩ := h.incl (Nat.zero_le s) hs
  rcases ends with rfl|rfl|⟨_,rim⟩
  · exact lo.not_ge l
  · exact hi.not_ge u
  exact Set.disjoint_left.mp (U.clear (a+r) (by have := h.room; omega) i _ (h.depth hs)) hz rim

#print axioms incl
#print axioms order
#print axioms depth
#print axioms place
#print axioms before
#print axioms clear

end Fan
end GNRS.Flat.Channel
