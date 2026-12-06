def load_scores(store, statement, completed):
    query_handle = store.cursor()
    query_handle.execute(statement)
    scores = query_handle.fetchall()
    if completed:
        query_handle.close()
    return query_handle, scores
