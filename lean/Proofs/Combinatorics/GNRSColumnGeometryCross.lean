import Proofs.Combinatorics.GNRSColumnGeometryRotation
import Proofs.Combinatorics.GNRSColumnRobust

/-!
# Disjoint connections cannot alternate around a vertex

Close two disjoint paths by their two pairs of edges at the common
vertex. The resulting circulations have no local intersection terms
elsewhere. Alternation would contribute two there. This argument
also applies if the connections use a subgraph of the ambient graph,
as required for undoing an edge contraction.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y z a b c d : V}
  {A B S : Set V}

namespace Spin

/-- The two incidences of an oriented edge. -/
def arc (x y i j : V) : ℤ := pulse x i * pulse y j - pulse y i * pulse x j

omit [Fintype V] in
lemma arc_anti (x y i j : V) : arc x y i j = -arc x y j i := by
  unfold arc
  ring

lemma arc_sum (x y i : V) : ∑ j, arc x y i j = pulse x i - pulse y i := by
  simp only [arc, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pulse, mul_one]

omit [Fintype V] in
lemma arc_zero {i j : V} (e : G.Adj x y) (off : ¬G.Adj i j) : arc x y i j = 0 := by
  have one : pulse x i * pulse y j = 0 := by
    by_cases hx : i = x
    · subst i
      have ne : j ≠ y := fun h => off (h.symm ▸ e)
      simp [pulse,ne]
    · simp [pulse,hx]
  have two : pulse y i * pulse x j = 0 := by
    by_cases hy : i = y
    · subst i
      have ne : j ≠ x := fun h => off (h.symm ▸ e.symm)
      simp [pulse,ne]
    · simp [pulse,hy]
  rw [arc,one,two,sub_zero]

/-- A walk inside A carries a unit of flow from start to finish.
Only the net flow is needed, so repeated vertices are harmless. -/
private lemma path (map : ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → H.Adj i j)
    {u v : A} (p : (G.induce A).Walk u v) :
    ∃ f : V → V → ℤ, (∀ i j, f i j = -f j i) ∧ (∀ i j, ¬H.Adj i j → f i j = 0) ∧
      (∀ i, ∑ j, f i j = pulse u.val i - pulse v.val i) ∧
      (∀ i ∉ A, ∀ j, f i j = 0) := by
  induction p with
  | nil => exact ⟨fun _ _ => 0, by simp⟩
  | @cons u v w e _ ih =>
    obtain ⟨f, anti, supp, bal, out⟩ := ih
    refine ⟨fun i j => arc u.val v.val i j + f i j, ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only
      rw [arc_anti,anti,neg_add]
    · intro i j off
      dsimp only
      rw [arc_zero (map _ u.property _ v.property e) off, supp _ _ off,add_zero]
    · intro i
      rw [Finset.sum_add_distrib,arc_sum,bal]
      ring
    · intro i hi j
      have hu : i ≠ u.val := fun eq => hi (eq.symm ▸ u.property)
      have hv : i ≠ v.val := fun eq => hi (eq.symm ▸ v.property)
      simp [arc,pulse,hu,hv,out i hi j]

/-- Close the path by the two prescribed edges to z. -/
theorem close_path (conn : (G.induce A).Connected)
    (map : ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → H.Adj i j)
    (ha : a ∈ A) (hc : c ∈ A) (hz : z ∉ A) (za : H.Adj z a) (zc : H.Adj z c) :
    ∃ f, Circulation H f ∧ f z = (fun j => pulse a j - pulse c j) ∧
      ∀ i ∉ A, i ≠ z → ∀ j, f i j = 0 := by
  obtain ⟨walk⟩ := conn.preconnected ⟨a,ha⟩ ⟨c,hc⟩
  obtain ⟨f, anti, supp, bal, out⟩ := path map walk
  refine ⟨fun i j => arc z a i j + f i j + arc c z i j, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i j
    rw [arc_anti, anti, arc_anti c z i j]
    ring
  · intro i j off
    rw [arc_zero za off, arc_zero zc.symm off, supp _ _ off, add_zero, add_zero]
  · intro i
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,arc_sum,arc_sum,bal]
    change pulse z i - pulse a i + (pulse a i - pulse c i) + (pulse c i - pulse z i) = 0
    ring
  · funext j
    simp [arc,pulse,za.ne,zc.ne,out z hz j,sub_eq_add_neg]
  · intro i hi ne j
    have na : i ≠ a := fun eq => hi (eq.symm ▸ ha)
    have nc : i ≠ c := fun eq => hi (eq.symm ▸ hc)
    simp [arc,pulse,na,nc,ne,out i hi j]

end Spin

/-- Alternation at z forbids disjoint paths in the remaining graph.
The edge map allows us to use a rotation after contracting an edge
while testing paths between the remaining original vertices. -/
theorem Rotation.no_pair (D : Rotation H) (hz : z ∉ S)
    (map : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → H.Adj i j)
    (za : H.Adj z a) (zb : H.Adj z b) (zc : H.Adj z c) (zd : H.Adj z d)
    (ab : D.rank z a < D.rank z b) (bc : D.rank z b < D.rank z c)
    (cd : D.rank z c < D.rank z d) : ¬ LinkedPair G S a b c d := by
  rintro ⟨A,B,hA,hB,ac,bd,dis,ha,hb,hc,hd⟩
  obtain ⟨f,hf,fz,fo⟩ := close_path ac
    (fun i hi j hj => map i (hA hi) j (hA hj)) ha hc (fun h => hz (hA h)) za zc
  obtain ⟨g,hg,gz,go⟩ := close_path bd
    (fun i hi j hj => map i (hB hi) j (hB hj)) hb hd (fun h => hz (hB h)) zb zd
  have rest (i : V) (_ : i ∈ Finset.univ) (ne : i ≠ z) :
      pair (D.rank i) (f i) (g i) = 0 := by
    by_cases h : i ∈ A
    · simp [pair,go i (Set.disjoint_left.mp dis h) ne]
    · simp [pair,fo i h ne]
  have zero := D.flat f g hf hg
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) rest, fz, gz,
    Spin.sub_left, Spin.sub_right, Spin.sub_right] at zero
  simp only [pair_pulse, sign_lt ab, sign_lt (ab.trans (bc.trans cd)), sign_gt bc,
    sign_lt cd] at zero
  omega

#print axioms Spin.arc_anti
#print axioms Spin.arc_sum
#print axioms Spin.arc_zero
#print axioms Spin.path
#print axioms Spin.close_path
#print axioms Rotation.no_pair

end GNRS.Column
