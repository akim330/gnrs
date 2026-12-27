import Proofs.Combinatorics.GNRSVortexSlots

/-!
# Alternation on one boundary circuit

Suppose a labeling of the flags is invariant at corners and across
every matching pair of a chosen boundary component except possibly
two. A change at the first exceptional pair forces different labels
on the two open arcs between the exceptional positions. In particular
two pairs alternating with those positions cannot have a common
label. The labels may be arbitrary types, including new boundary
components arising from another choice of edges.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap

variable {W I L : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  [Finite I] {R : Set (Sym2 W)} {o x y z t : I} {f : I → L}

/-- For a nonexceptional pair either flag reads the same value as
its incoming flag in the traversal. -/
lemma read_slot (hx : D.place R x = D.place R o) (hm : f (D.mate R x) = f x) :
    f (D.visit R o (D.slot R o x).val) = f x := by
  rcases D.slot_spec hx with h | h
  · exact congrArg f h.symm
  · have e := (congrArg (D.mate R) h).trans (D.mate_mate R _)
    exact (congrArg f e.symm).trans hm

/-- A change at a matching pair is visible as a change of labels
at successive traversal times, regardless of its orientation. -/
lemma jump_slot (hx : D.place R x = D.place R o) (hc : ∀ i, f (D.c i) = f i)
    (jump : f x ≠ f (D.mate R x)) :
    f (D.visit R o (D.slot R o x).val) ≠ f (D.visit R o ((D.slot R o x).val + 1)) := by
  rw [D.visit_succ, hc]
  intro he
  apply jump
  rcases D.slot_spec hx with h | h
  · exact (congrArg f h).trans (he.trans (congrArg f (congrArg (D.mate R) h.symm)))
  · have e := (congrArg (D.mate R) h).trans (D.mate_mate R _)
    exact (congrArg f h).trans (he.symm.trans (congrArg f e.symm))

/-- Traverse any time interval that uses no exceptional pair. -/
lemma read_interval (hc : ∀ i, f (D.c i) = f i)
    (hm : ∀ i, D.place R i = D.place R o → D.slot R o i ≠ D.slot R o x →
      D.slot R o i ≠ D.slot R o z → f (D.mate R i) = f i)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.span R o + 1)
    (skip : ∀ k, a ≤ k → k < b → k ≠ (D.slot R o x).val ∧ k ≠ (D.slot R o z).val) :
    f (D.visit R o a) = f (D.visit R o b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have h := skip b hab (Nat.lt_succ_self _)
    have ne (v : I) (e : b ≠ (D.slot R o v).val) :
        D.slot R o (D.visit R o b) ≠ D.slot R o v := by
      rw [D.slot_visit _ _ _ (by omega)]
      exact fun eq => e (congrArg Fin.val eq)
    rw [D.visit_succ, hc, hm _ (D.place_visit _ _ _) (ne _ h.1) (ne _ h.2)]
    exact ih (by omega) (fun k hk hl => skip k hk (by omega))

/-- The two alternating positions have different labels. The first
open arc is an ordinary interval and the second wraps at the
starting flag, where periodicity gives exact agreement. -/
theorem alternating (hx : D.place R x = D.place R o) (hy : D.place R y = D.place R o)
    (_hz : D.place R z = D.place R o) (ht : D.place R t = D.place R o)
    (hxy : D.slot R o x < D.slot R o y) (hyz : D.slot R o y < D.slot R o z)
    (hzt : D.slot R o z < D.slot R o t)
    (hc : ∀ i, f (D.c i) = f i)
    (hm : ∀ i, D.place R i = D.place R o → D.slot R o i ≠ D.slot R o x →
      D.slot R o i ≠ D.slot R o z → f (D.mate R i) = f i)
    (jump : f x ≠ f (D.mate R x)) : f y ≠ f t := by
  have hy' := D.read_slot hy (hm _ hy hxy.ne' hyz.ne)
  have ht' := D.read_slot ht (hm _ ht (hxy.trans (hyz.trans hzt)).ne' hzt.ne')
  have inside := D.read_interval hc hm (a := (D.slot R o x).val + 1)
    (b := (D.slot R o y).val) (by omega) (by omega) (by intros; omega)
  have back := D.read_interval hc hm (a := (D.slot R o t).val)
    (b := D.span R o + 1) (by omega) le_rfl (by intros; omega)
  have front := D.read_interval hc hm (a := 0)
    (b := (D.slot R o x).val) (by omega) (by omega) (by intros; omega)
  rw [D.visit_period] at back
  rw [D.visit_zero] at front
  intro he
  exact D.jump_slot hx hc jump
    (front.symm.trans (back.symm.trans (ht'.trans
      (he.symm.trans (hy'.symm.trans inside.symm)))))

#print axioms read_slot
#print axioms jump_slot
#print axioms read_interval
#print axioms alternating

end GNRS.Vortex.FlagMap
