import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q18_0 : qGoal base v18 e0 :=
  qIndexed_sound base (p:=[v18, v14, v10, v3, v2, v1, v6, v8, v5, v7, v4, v11, v26, v22, v20, v23, v27, v24, v25, v21, v17, v16, v19, v15, v12, v13, v9, v0])
    (q:=[e19, e13, e40, e2, e1, e9, e5, e7, e4, e6, e41, e37, e31, e28, e29, e32, e35, e33, e30, e24, e21, e23, e20, e17, e15, e12, e39]) (by decide)

theorem q18_1 : qGoal base v18 e1 :=
  qIndexed_sound base (p:=[v18, v16, v17, v21, v20, v22, v26, v24, v25, v9, v13, v12, v14, v10, v27, v23, v19, v15, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e22, e21, e24, e27, e28, e31, e34, e33, e36, e12, e15, e16, e13, e38, e32, e26, e20, e14, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q18_2 : qGoal base v18 e2 :=
  qIndexed_sound base (p:=[v18, v16, v17, v21, v20, v22, v26, v11, v15, v19, v23, v27, v24, v25, v9, v13, v12, v14, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e22, e21, e24, e27, e28, e31, e37, e14, e20, e26, e32, e35, e33, e36, e12, e15, e16, e13, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q18_3 : qGoal base v18 e3 :=
  qIndexed_sound base (p:=[v18, v14, v10, v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v12, v15, v19, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v4])
    (q:=[e19, e13, e40, e2, e10, e4, e7, e5, e9, e0, e39, e12, e15, e17, e20, e23, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e41]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
