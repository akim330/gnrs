import Proofs.Combinatorics.GNRSStripOuterPath

/-!
# A path bypassing the chosen strip through each charged vertex

Concatenate the two paths supplied by an earlier and a later
window. The two windows are disjoint, and neither contains a
deleted vertex. The witness avoids every third window, and the
terminal legs on both sides are preserved in the literal path.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p₀ w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


/-- A pair of arms certifying the bypass. -/
structure Bypass (U : Channel G n d) (c : ℕ) (m : Marks M R) (W : Blocks w q)
    (Z : Set V) (i : Fin q) (t : ℕ) (x : V) where
  paid : x ∈ Z
  active : x ∈ S
  j : Fin q
  l : Fin q
  early : j < i
  late : i < l
  before : M.Quiet W Z j
  after : M.Quiet W Z l
  left : OuterPath U c m W Z j t x
  right : OuterPath U c m W Z l t x

namespace Bypass
variable (p : Bypass U c m W Z i t x)

/-- The two ends are named in the normalized order of the bars. -/
def start := m.pin p.left.bank p.left.col.val
def finish := m.pin p.right.bank p.right.col.val
def support := nodes p.left.path ∪ nodes p.right.path

include p

lemma dis (w : V) (h : w ∈ p.left.path) (z : w ∈ p.right.path) : w = x := by
  by_contra ne
  exact Set.disjoint_left.mp (available_disjoint p.before.clean (p.early.trans p.late).ne)
    ((p.left.within h).resolve_left ne) ((p.right.within z).resolve_left ne)

lemma mem : x ∈ p.support := .inl p.left.line.start

lemma place : p.support ⊆ S := by
  rintro y (h|h)
  · rcases p.left.within h with rfl|m
    · exact p.active
    exact available_sub _ _ _ _ _ m
  rcases p.right.within h with rfl|m
  · exact p.active
  exact available_sub _ _ _ _ _ m

lemma unique : p.support ∩ Z = {x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨p.mem,p.paid⟩)
  rintro y ⟨h|h,z⟩
  · exact (p.left.within h).resolve_right (Set.disjoint_right.mp (Belt.room_clear p.before) z)
  exact (p.right.within h).resolve_right (Set.disjoint_right.mp (Belt.room_clear p.after) z)

lemma ends : p.support ∩ R = {p.start,p.finish} := by
  apply Set.Subset.antisymm
  · rintro y ⟨h|h,z⟩
    · exact .inl (p.left.sole y h z)
    exact .inr (p.right.sole y h z)
  rintro y (rfl|e)
  · exact ⟨.inl p.left.line.finish,m.old _ p.left.col.isLt (m.point _ p.left.col.isLt)⟩
  have : y = p.finish := e
  subst y
  exact ⟨.inr p.right.line.finish,m.old _ p.right.col.isLt (m.point _ p.right.col.isLt)⟩

lemma other {r : Fin q} (left : p.j ≠ r) (right : p.l ≠ r) :
    Disjoint p.support (M.area W r Z) := by
  apply Set.disjoint_left.mpr
  intro y h b
  have ne : y ≠ x := by rintro rfl; exact (Belt.inside_area b).2 p.paid
  rcases h with m|m
  · exact Set.disjoint_left.mp (available_disjoint p.before.clean left)
      ((p.left.within m).resolve_left ne) (.inl b)
  exact Set.disjoint_left.mp (available_disjoint p.after.clean right)
    ((p.right.within m).resolve_left ne) (.inl b)

lemma avoids : Disjoint p.support (M.area W i Z) := p.other p.early.ne p.late.ne.symm

theorem line {r : ℕ} (room : t+r < c) :
    ∃ L, Line G p.start p.finish L ∧ nodes L = p.support ∧
      (U.leg (c-r) c p.left.lane).reverse <+: L ∧ U.leg (c-r) c p.right.lane <:+ L := by
  obtain ⟨L,path,left,right,eq⟩ := p.left.line.reverse.join p.right.line
    (fun z h m => p.dis z (List.mem_reverse.mp h) m)
  rw [nodes_reverse] at eq
  exact ⟨L,path,eq,(List.reverse_prefix.mpr (p.left.suffix room)).trans left,
    (p.right.suffix room).trans right⟩

#print axioms start
#print axioms finish
#print axioms support
#print axioms dis
#print axioms mem
#print axioms place
#print axioms unique
#print axioms ends
#print axioms other
#print axioms avoids
#print axioms line
end Bypass
#print axioms Bypass
end GNRS.Strip
