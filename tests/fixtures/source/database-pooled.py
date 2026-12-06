from sqlalchemy import create_engine
from sqlalchemy.pool import QueuePool


def open_database(url):
    return create_engine(url, poolclass=QueuePool)


def balances(connection):
    return connection.exec_driver_sql("SELECT amount FROM balances WHERE account = 7;").fetchall()
