import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q11_3 : qGoal base v11 e3 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v6, v8, v5, v7, v4])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e9, e5, e7, e4, e6]) (by decide)

theorem q11_4 : qGoal base v11 e4 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v1, v0, v5])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e6, e3, e9, e0, e8]) (by decide)

theorem q11_5 : qGoal base v11 e5 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4, v6])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e4, e6, e3]) (by decide)

theorem q11_6 : qGoal base v11 e6 :=
  qIndexed_sound base (p:=[v11, v10, v9, v0, v1, v2, v3, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7])
    (q:=[e13, e12, e24, e0, e1, e2, e25, e23, e19, e16, e18, e26, e3, e5, e7, e4]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
