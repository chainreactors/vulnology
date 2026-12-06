import java.sql.Connection;
import java.sql.DriverManager;
import java.sql.SQLException;
import javax.sql.DataSource;

final class LedgerComponent {
    private final DataSource ledgerPool;

    LedgerComponent(DataSource ledgerPool) {
        this.ledgerPool = ledgerPool;
    }

    Connection acquire(String url, boolean managed) throws SQLException {
        if (managed) {
            return ledgerPool.getConnection();
        }
        return DriverManager.getConnection(url);
    }

    Connection pooled() throws SQLException {
        return ledgerPool.getConnection();
    }

    Connection throughGateway(LedgerGateway gateway, long account, String url, boolean direct) throws SQLException {
        if (direct) {
            return gateway.open(url);
        }
        return gateway.open(account);
    }
}

final class LedgerGateway {
    private final DataSource accounts;

    LedgerGateway(DataSource accounts) {
        this.accounts = accounts;
    }

    Connection open(String url) throws SQLException {
        return DriverManager.getConnection(url);
    }

    Connection open(long account) throws SQLException {
        return accounts.getConnection();
    }
}
