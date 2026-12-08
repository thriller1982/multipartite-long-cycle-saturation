import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q3_6 : qGoal base v3 e6 :=
  qIndexed_sound base (p:=[v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v7])
    (q:=[e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e10]) (by decide)

theorem q3_7 : qGoal base v3 e7 :=
  qIndexed_sound base (p:=[v3, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13, v9, v0, v1, v2, v7, v5])
    (q:=[e11, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15, e12, e39, e0, e1, e10, e4]) (by decide)

theorem q3_8 : qGoal base v3 e8 :=
  qIndexed_sound base (p:=[v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem q3_9 : qGoal base v3 e9 :=
  qIndexed_sound base (p:=[v3, v2, v7, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13, v9, v0, v1])
    (q:=[e2, e10, e4, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15, e12, e39, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
