import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_19 : qGoal base v15 e19 :=
  qIndexed_sound base (p:=[v15, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v16, v14])
    (q:=[e17, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e18, e16]) (by decide)

theorem q15_20 : qGoal base v15 e20 :=
  qIndexed_sound base (p:=[v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v14, v16, v11, v10, v9])
    (q:=[e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e19, e16, e22, e13, e12]) (by decide)

theorem q15_21 : qGoal base v15 e21 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10])
    (q:=[e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12]) (by decide)

theorem q15_22 : qGoal base v15 e22 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v11])
    (q:=[e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
