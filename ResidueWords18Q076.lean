import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q11_7 : qGoal base v11 e7 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4, v6, v8])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e4, e6, e3, e5]) (by decide)

theorem q11_8 : qGoal base v11 e8 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v5, v8, v6, v1, v0])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e4, e7, e5, e9, e0]) (by decide)

theorem q11_9 : qGoal base v11 e9 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v8, v5, v0, v1])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e6, e3, e5, e7, e8, e0]) (by decide)

theorem q11_10 : qGoal base v11 e10 :=
  qIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
