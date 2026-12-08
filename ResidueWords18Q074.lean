import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_26 : qGoal base v10 e26 :=
  qIndexed_sound base (p:=[v10, v9, v14, v17, v15, v13, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e12, e20, e19, e17, e15, e18, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem q11_0 : qGoal base v11 e0 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem q11_1 : qGoal base v11 e1 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v8, v5, v0, v1])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e6, e3, e5, e7, e8, e0]) (by decide)

theorem q11_2 : qGoal base v11 e2 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
