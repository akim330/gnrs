import Proofs.Combinatorics.GNRSTilesInsert

/-!
# The new central strip has the canonical corner label

Pin labels determine the four open intervals uniquely on a
simple cycle. Thus the inherited central order is exactly the
one obtained by choosing these pins at the outset.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y  : List V} {a b c x y z w : V}
  {S T D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- A simple perimeter, read from a prescribed element, has
only one possible linear list. -/
theorem fixed_start (nd : (x :: L).Nodup) (e : (x :: L) ~r (x :: M)) : L = M := by
  obtain ⟨n,hn,eq⟩ := List.isRotated_iff_mod.mp e
  rcases hn.eq_or_lt with h|h
  · rw [h,List.rotate_length] at eq
    exact (List.cons.inj eq).2
  cases n with
  | zero => simpa using eq
  | succ k =>
    rw [List.rotate_eq_drop_append_take hn,List.drop_succ_cons] at eq
    have old : x ∉ L.drop k :=
      fun g => (List.nodup_cons.mp nd).1 (List.mem_of_mem_drop g)
    have pos : 0 < (L.drop k).length := by simp at h ⊢; omega
    cases q : L.drop k with
    | nil => simp [q] at pos
    | cons v t =>
      rw [q,List.cons_append] at eq
      exact (old (by rw [q,(List.cons.inj eq).1]; simp)).elim

/-- Splitting at a marked element recovers unique intervals. -/
theorem fixed_split (nd : (L ++ x :: M).Nodup) (e : L ++ x :: M = U ++ x :: O) :
    L = U ∧ M = O := by
  induction L generalizing U with
  | nil =>
    cases U with
    | nil => exact ⟨rfl,(List.cons.inj e).2⟩
    | cons v t =>
      rw [e] at nd
      have k := (List.cons.inj e).1
      exact ((List.nodup_cons.mp nd).1
        (List.mem_append_right _ (List.mem_cons.mpr (.inl k.symm)))).elim
  | cons v t ih =>
    cases U with
    | nil =>
      exact ((List.nodup_cons.mp nd).1
        (List.mem_append_right _ (List.mem_cons.mpr (.inl (List.cons.inj e).1)))).elim
    | cons u s =>
      obtain ⟨r,t⟩ := ih nd.of_cons (List.cons.inj e).2
      exact ⟨congrArg₂ List.cons (List.cons.inj e).1 r,t⟩

/-- Four corner names in order determine the full labelled record. -/
theorem fixed_corners {e : Corners V} (nd : d.rim.Nodup) (rot : d.rim ~r e.rim)
    (a : d.a = e.a) (b : d.b = e.b) (c : d.c = e.c) (r : d.r = e.r) : d = e := by
  rcases d with ⟨a₁,U,b₁,W,c₁,O,r₁,N⟩
  rcases e with ⟨a₂,U',b₂,W',c₂,O',r₂,N'⟩
  dsimp only at a b c r
  subst a₂ b₂ c₂ r₂
  simp only [Corners.rim,Depth.Strip.four] at nd rot
  have same := fixed_start nd rot
  obtain ⟨rfl,h⟩ := fixed_split nd.of_cons same
  have k := nd.of_cons.of_append_right.of_cons
  obtain ⟨rfl,t⟩ := fixed_split k h
  obtain ⟨rfl,rfl⟩ := fixed_split k.of_append_right.of_cons t
  rfl

open GNRS.Strip (Belt Marks Label)
variable {R : Set V} {p k w₀ h a₀ b₀ : ℕ}
  {base : Belt G S p w₀ h k} {m : Marks base R}

theorem Division.label
    (E : Division H T (d.box X Y) a₀ b₀ i j m.pin bar)
    (z : Label m l a₀ b₀ r d) :
    Label m l i j r (E.center d.W d.N) := by
  have n := z.order
  obtain ⟨e,h⟩ := m.label (n.1.trans E.li) E.ij (E.jr.trans n.2.2.1) n.2.2.2
  have rot : (E.center d.W d.N).rim ~r m.rim l (r+1) :=
    (E.order d.W d.N).symm.trans z.rim
  have eq := fixed_corners (rot.nodup_iff.mpr (m.rim_nd _ n.2.2.2))
    (rot.trans h.rim.symm) h.a.symm h.b.symm h.c.symm h.low.symm
  rwa [eq]

#print axioms fixed_start
#print axioms fixed_split
#print axioms fixed_corners
#print axioms Division.label

end GNRS.Tiles
