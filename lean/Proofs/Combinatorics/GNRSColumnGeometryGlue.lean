import Proofs.Combinatorics.GNRSColumnGeometrySeam

/-!
# Gluing flat rotations along a separator of size at most two

The extra local determinant at one shared vertex agrees with the one
at the other, because every individual flux changes sign. Swap the two
blocks at exactly one end. Both extra terms then cancel. The same
construction works at separators of sizes zero and one.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Seam
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B C : Set V}
  {x y : V} {c d : V → V → ℤ} (P : Seam G A B C)

/-- The mixed correction, with T choosing which block comes first. -/
def error (A B C T : Set V) (c d : V → V → ℤ) :=
  keep C (fun x => if x ∈ T then delta A B c d x else delta B A c d x)

/-- Sum with only two possible nonzero terms. -/
lemma sum_two (f : V → ℤ) (ne : x ≠ y) :
    ∑ z, keep {x,y} f z = f x + f y := by
  have expand (i : V) : keep {x,y} f i = pulse x i * f x + pulse y i * f y := by
    by_cases ix : i = x
    · subst i
      simp [keep,pulse,ne]
    by_cases iy : i = y
    · subst i
      simp [keep,pulse,ne.symm]
    simp [keep,pulse,ix,iy]
  simp only [expand,Finset.sum_add_distrib,← Finset.sum_mul,sum_pulse,one_mul]

include P

/-- Select the order of the two blocks simultaneously for all flows. -/
lemma choose_flip : ∃ T : Set V, ∀ c d, Circulation G c → Circulation G d →
    ∑ x, error A B C T c d x = 0 := by
  rcases P.left.size.eq_or_lt with eq | lt
  · obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp eq
    refine ⟨{x}, ?_⟩
    intro c d hc hd
    have hx : x ∈ ({x,y} : Set V) := by simp
    have hy : y ∈ ({x,y} : Set V) := by simp
    have opp (D : Set V) (W : Wall G D {x,y}) (f : V → V → ℤ) (hf : Circulation G f) :
        flux D f y = -flux D f x := by
      have balance := W.opposite hf hx hy ne
      omega
    unfold error
    rw [sum_two _ ne]
    simp only [Set.mem_singleton_iff,ite_true,ite_eq_right ne.symm,delta,
      opp _ P.right _ hc,opp _ P.right _ hd,opp _ P.left _ hc,opp _ P.left _ hd]
    ring
  rcases (Set.ncard_le_one_iff_eq (s := C)).mp (show C.ncard ≤ 1 by omega) with
    rfl | ⟨x,rfl⟩
  · exact ⟨∅,by simp [error,keep]⟩
  refine ⟨∅,?_⟩
  intro c d hc hd
  have cz := P.left.flux_zero hc
  have dz := P.left.flux_zero hd
  simp [keep] at cz dz
  simp [error,keep,delta,cz,dz]

/-- The actual order is inherited in both interiors. At boundary
vertices use the specified order of the two bundles. -/
def joined (D : Rotation (panel G A C)) (E : Rotation (panel G B C)) (T : Set V) (x : V) :=
  if x ∈ C then
    if x ∈ T then bundle A C (D.rank x) (E.rank x) else bundle B C (E.rank x) (D.rank x)
  else if x ∈ A then D.rank x else E.rank x

lemma joined_inj (D : Rotation (panel G A C)) (E : Rotation (panel G B C)) (T : Set V) (x : V) :
    Set.InjOn (joined D E T x) (G.neighborSet x) := by
  unfold joined
  split
  · rename_i hx
    split
    · exact P.bundle_inj D E hx
    · exact P.flip.bundle_inj E D hx
  · rename_i nx
    split
    · rename_i hx
      exact fun _ hi _ hj => D.inj x (P.left.inside hx hi) (P.left.inside hx hj)
    · rename_i na
      intro i hi j hj
      have hx : x ∈ B := ((P.full hi).resolve_right nx).resolve_left na
      exact E.inj x (P.right.inside hx hi) (P.right.inside hx hj)

lemma joined_pair {D : Rotation (panel G A C)} {E : Rotation (panel G B C)}
    (da : Wall.Leads D) (db : Wall.Leads E) (T : Set V)
    (hc : Circulation G c) (hd : Circulation G d) (x : V) :
    pair (joined D E T x) (c x) (d x) =
      pair (D.rank x) (projectFlow A C c x) (projectFlow A C d x) +
      pair (E.rank x) (projectFlow B C c x) (projectFlow B C d x) + error A B C T c d x := by
  by_cases hx : x ∈ C
  · rw [P.left.panel_pair da hc hd hx,P.right.panel_pair db hc hd hx,
      joined,ite_eq_left hx,error,keep_in hx]
    split
    · exact P.bundle_pair _ _ hc hd hx
    · rw [P.flip.bundle_pair _ _ hc hd hx,add_comm (pair (E.rank x) _ _)]
  rw [joined,ite_eq_right hx,error,keep_out hx,add_zero]
  by_cases ha : x ∈ A
  · have off : x ∉ B ∪ C := fun h => h.elim (Set.disjoint_left.mp P.dis ha) hx
    rw [ite_eq_left ha,Wall.interior ha,Wall.interior ha,Wall.exterior off]
    simp [pair]
  rw [ite_eq_right ha,Wall.exterior (show x ∉ A ∪ C from fun h => h.elim ha hx)]
  by_cases hb : x ∈ B
  · rw [Wall.interior hb,Wall.interior hb]
    simp [pair]
  have off : x ∉ B ∪ C := fun h => h.elim hb hx
  have zero : c x = 0 := by
    ext i
    exact hc.support _ _ fun e => (P.full e).elim (fun h => h.elim ha hb) hx
  rw [Wall.exterior off,zero]
  simp [pair]

/-- Glue on the original graph even when the shared edge was only
a virtual edge in the two pieces. -/
theorem glue (left : Nonempty (Rotation (panel G A C)))
    (right : Nonempty (Rotation (panel G B C))) : Nonempty (Rotation G) := by
  obtain ⟨D,da⟩ := P.left.aligned left.some
  obtain ⟨E,db⟩ := P.right.aligned right.some
  obtain ⟨T,zero⟩ := P.choose_flip
  refine ⟨⟨joined D E T, P.joined_inj D E T, ?_⟩⟩
  intro c d hc hd
  simp_rw [P.joined_pair da db T hc hd,Finset.sum_add_distrib]
  rw [D.flat _ _ (P.left.project hc) (P.left.project hd),
    E.flat _ _ (P.right.project hc) (P.right.project hd),zero _ _ hc hd]
  rfl

#print axioms sum_two
#print axioms choose_flip
#print axioms joined_inj
#print axioms joined_pair
#print axioms glue

end GNRS.Column.Seam
