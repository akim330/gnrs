import Proofs.Combinatorics.GNRSCylinderFour

/-!
# Surviving branches in a compressed disk

Mark the branches containing at least one attachment of a discarded
component. Every neighbor of a swallowed branch either lies in the
same component or is marked. Branch disjointness bounds the number
of marks by three, whereas the cylindrical boundary lemma forces four.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {n p : ℕ} {G H : SimpleGraph V} {M : Grid.Model H n}
  {D K S C : Set V} {f : Fin p → V} {x y : V} {i j l : Fin n}

open Boundary

variable {u v : Fin n × Fin n}

lemma Cylinder.across (c : Cylinder D f M) (i : Fin n) (h : Next j l) :
    Touch H (M.branch (i,j)) (M.branch (i,l)) := by
  rcases h with h|⟨a,b⟩
  · apply M.edge
    apply boxProd_adj_right.mpr
    rw [pathGraph_adj]
    omega
  exact c.wrap i l j b a

lemma along (M : Grid.Model H n) (j : Fin n)
    (h : i.val + 1 = l.val ∨ l.val + 1 = i.val) :
    Touch H (M.branch (i,j)) (M.branch (l,j)) := by
  apply M.edge
  apply boxProd_adj_left.mpr
  rw [pathGraph_adj]
  omega

/-- Follow a touching branch up to its first retained vertex. -/
lemma Cylinder.follow (c : Cylinder D f M)
    (h : M.branch u ⊆ part H (D \ K) x) (t : Touch H (M.branch u) (M.branch v)) :
    M.branch v ⊆ part H (D \ K) x ∨
      (M.branch v ∩ ports H K (part H (D \ K) x)).Nonempty := by
  apply or_iff_not_imp_right.mpr
  intro bad
  have step (a b : V) (ha : a ∈ part H (D \ K) x)
      (hb : b ∈ M.branch v) (e : H.Adj a b) : b ∈ part H (D \ K) x :=
    part_closed ha ⟨c.inside v hb,fun m => bad ⟨b,hb,m,a,ha,e.symm⟩⟩ e
  obtain ⟨a,ha,b,hb,e⟩ := t
  exact fun _ hz => propagate (M.connected v) hb (step a b (h ha) hb e)
    (fun u _ v hv e hu => step u v hu hv e) hz

lemma Cylinder.color (c : Cylinder D f M) (keep : Set.range f ⊆ K) (x : V) :
    Coloring (fun i j => M.branch (i,j) ⊆ part H (D \ K) x)
      (fun i j => (M.branch (i,j) ∩ ports H K (part H (D \ K) x)).Nonempty) := by
  refine ⟨?_,fun i j k e h => c.follow h (along M j e),
    fun i j k e h => c.follow h (c.across i e),
    fun i j k e h => c.follow h (c.across i e).symm⟩
  obtain ⟨g,_,b⟩ := c.order
  intro i j a h
  exact (part_sub H _ _ (h (b _ a j))).2 (keep ⟨g j,rfl⟩)

lemma marks [Finite V] (M : Grid.Model H n) (S : Set V) :
    {z : Fin n × Fin n | (M.branch z ∩ S).Nonempty}.ncard ≤ S.ncard := by
  let T := {z : Fin n × Fin n | (M.branch z ∩ S).Nonempty}
  choose w b m using show ∀ z : T, ∃ v ∈ M.branch z, v ∈ S from fun z => z.property
  have inj : Function.Injective w := by
    intro i j e
    by_contra neq
    exact Set.disjoint_left.mp (M.disjoint i j (fun h => neq (Subtype.ext h))) (b i)
      (e.symm ▸ b j : w i ∈ M.branch j)
  exact le_trans (le_of_eq (Nat.card_coe_set_eq T).symm)
    (Nat.card_le_card_of_injective (fun z => (⟨w z,m z⟩ : S))
      (fun _ _ e => inj (congrArg Subtype.val e)) |>.trans_eq (Nat.card_coe_set_eq _))

theorem Cylinder.survives [Finite V] (c : Cylinder D f M) (keep : Set.range f ⊆ K)
    (small : Small H D K) (hi : i.val + 1 < n) (j : Fin n) :
    (M.branch (i,j) ∩ K).Nonempty := by
  by_contra off
  obtain ⟨x,hx⟩ := Disc.inhabited (M.connected (i,j))
  have sub : M.branch (i,j) ⊆ D \ K :=
    fun y hy => ⟨c.inside _ hy,fun k => off ⟨y,hy,k⟩⟩
  have swallowed : M.branch (i,j) ⊆ part H (D \ K) x :=
    fun _ hy => Via.along (M.connected _) sub hx hy
  have big := (c.color keep x).four c.size swallowed hi
  exact (not_le_of_gt big) ((marks M _).trans (small _ (part_sub H _ x)
    (part_connected H (sub hx))))


#print axioms Cylinder.across
#print axioms along
#print axioms Cylinder.follow
#print axioms Cylinder.color
#print axioms marks
#print axioms Cylinder.survives

end GNRS.Flat
