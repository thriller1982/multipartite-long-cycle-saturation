import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q24_0 : qGoal base v24 e0 :=
  qIndexed_sound base (p:=[v24, v25, v21, v20, v22, v26, v11, v4, v7, v5, v8, v6, v1, v2, v3, v10, v27, v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v0])
    (q:=[e33, e30, e27, e28, e31, e37, e41, e6, e4, e7, e5, e9, e1, e2, e40, e38, e32, e26, e20, e17, e16, e19, e22, e21, e18, e12, e39]) (by decide)

theorem q24_1 : qGoal base v24 e1 :=
  qIndexed_sound base (p:=[v24, v25, v9, v13, v12, v15, v19, v23, v27, v10, v14, v18, v16, v17, v21, v20, v22, v26, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e33, e36, e12, e15, e17, e20, e26, e32, e38, e13, e19, e22, e21, e24, e27, e28, e31, e37, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q24_2 : qGoal base v24 e2 :=
  qIndexed_sound base (p:=[v24, v25, v9, v13, v12, v14, v18, v16, v17, v21, v20, v22, v26, v11, v15, v19, v23, v27, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e33, e36, e12, e15, e16, e19, e22, e21, e24, e27, e28, e31, e37, e14, e20, e26, e32, e38, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q24_3 : qGoal base v24 e3 :=
  qIndexed_sound base (p:=[v24, v25, v21, v20, v23, v27, v10, v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v17, v16, v19, v15, v12, v14, v18, v22, v26, v11, v4])
    (q:=[e33, e30, e27, e29, e32, e38, e40, e2, e10, e4, e7, e5, e9, e0, e39, e12, e18, e21, e23, e20, e17, e16, e19, e25, e31, e37, e41]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
