def read_sample(connection, query, cleanup, use_primary):
    primary = connection.cursor()
    spare = connection.cursor()
    primary.execute(query)
    rows = primary.fetchall()
    if cleanup:
        target = primary if use_primary else spare
        target.close()
    return primary, spare, rows
